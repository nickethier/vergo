package core

import (
	"errors"
	"go/ast"
	"go/token"
	"go/types"
	"reflect"
	"slices"

	"golang.org/x/tools/go/ssa"
)

// A model has either pointers as values or structs that functions change for
// their caller, but not both. A constructor with options often needs both:
//
//	func New(opts ...Option) *Client {
//		c := config{timeout: time.Second}
//		for _, o := range opts {
//			o(&c)
//		}
//		return &Client{http: &http.Client{Timeout: c.timeout}}
//	}
//
// For a function that has no other model, this copy has the code of a function
// that gets the address of a local variable where the call is, see inline.go.
// The code then uses the variable itself, so nothing gets its address. What is
// left are pointers that nothing writes through.
//
// Mostly the call is a statement of its own. If an expression has it, as in
//
//	if err := s.setup(&c); err != nil {
//
// Vergo first tries to call the function as it is. If that fails too, the code
// goes before the statement, as far as canHoist allows that.
//
// Another copy is for a slice in a local variable that code both replaces and
// changes, as in
//
//	last := &rows[len(rows)-1]
//	last.cells = append(last.cells, c)
//
// The copy moves the variable to a struct, see shared_state.go. The stores are
// then those of held_slices.go.

// The last one is only for rules. A function has a loop over a parameter, and a caller
// gives it a map of its own, or a run calls it twice with one map:
//
//	func Names(m map[string]int) []string { for k := range m { ... } ... }
//
// A model with one order for the loop needs a map whose order is an input. If the
// order makes no difference, the copy does not have one.

// moreCopies says what a copy does for a function that has no other model.
type moreCopies struct {
	flat   bool // It has the code of functions that change a local struct.
	writes bool // It moves slices with stores to their elements to a struct.
	chains bool // It follows pointers through calls that return them, see made_pointers.go.
	inputs bool // It copies the structs behind the pointers that a rule gets, see own_pointers.go.
	calls  bool // With flat, that also holds for a call inside an expression, as in if fill(&c) != nil.
	lists  bool // It has the code of functions that change a list of their caller, see changed_lists.go.
	owned  bool // It copies the lists that a rule gets and changes.
	nils   bool // It can panic earlier than Go, see madePointer.
	orders bool // Loops over a parameter with a map have no order either, see any_order.go.
	shares bool // Literals for code from outside share the variables around them, see allHanded.
}

// help reports whether such a copy can differ from the original.
func (m moreCopies) help(r copyReason) bool {
	return m.flat && r.lends || m.chains && r.chains || m.writes && r.writes || m.inputs || m.lists && r.changed || m.orders
}

// Each alternative names the transformation it can use. The first successful
// model wins, so keep this order independent of the order of the guards.
type copyAlternative struct {
	name string
	more moreCopies
}

var copyAlternatives = [...]copyAlternative{
	{"inline local mutations", moreCopies{flat: true}},
	{"lift written slices", moreCopies{writes: true}},
	{"inline and lift", moreCopies{flat: true, writes: true}},
	{"inline expression calls", moreCopies{flat: true, calls: true}},
	{"inline expression calls and lift", moreCopies{flat: true, calls: true, writes: true}},
	{"follow returned pointers", moreCopies{flat: true, chains: true}},
	{"follow returned pointers and lift", moreCopies{flat: true, chains: true, writes: true}},
	{"independent map order", moreCopies{orders: true}},
	{"map order with shared captures", moreCopies{orders: true, shares: true}},
}

type copyPlan struct {
	reason                  copyReason
	results                 *types.Tuple
	borrow, write, inputs   bool
	localOrder, sharedOrder bool
	stays                   bool // An earlier attempt left a call inside an expression.
}

// A decision records the applicable transformation or its first failed guard.
// These reasons are internal. If all attempts fail, keep the original diagnostic.
type copyDecision struct {
	copyAlternative
	skip string
}

// Decide lazily. Trying one copy can enable an expression call in the next.
func (p *copyPlan) decisions(yield func(copyDecision) bool) {
	for _, a := range copyAlternatives {
		if !yield(copyDecision{a, p.skip(a.more)}) {
			return
		}
	}
}

func (p *copyPlan) skip(m moreCopies) string {
	r := p.reason
	switch {
	case m.shares:
		// This last fallback can reach a loop in a callee even when the root
		// itself has no map loop.
		if !p.sharedOrder {
			return "no rule failure involving shared map order"
		}
	case m.orders && !(p.localOrder && r.orders):
		return "no eligible local map loop"
	case m.flat && !m.chains && !(p.borrow && (r.lends || p.inputs)):
		return "no eligible borrowed local or rule input"
	case m.writes && !(p.write && r.writes):
		return "no eligible slice write"
	case m.calls && !p.stays:
		return "no remaining expression call"
	case m.chains && !(r.chains && (p.borrow || p.write)):
		return "no eligible pointer chain"
	case (m.calls || m.chains) && samePointers(p.results):
		// Inlining a call in a return statement can turn two names for one
		// pointer into two independent results.
		return "pointer results may alias"
	}
	return ""
}

// lastRoot tries these copies. It returns nil if none helps. A scan looks at many
// functions, so err, which says why f has no model, has to be about such code. The
// error of a rule can come from another function.
func (g *graph) lastRoot(f *ssa.Function, args []types.Type, err error) *Program {
	obj, ok := f.Object().(*types.Func)
	if !ok || g.errors.sources == nil || g.linked || g.owned || g.unknown != nil && !(g.rule && g.plainCalls) {
		return nil
	}
	if args == nil {
		args = defaultArguments(obj.Signature())
	}
	r := g.errors.sources.reason(obj)
	inputs := false
	if g.rule {
		src, decl := g.errors.sources.declaration(obj)
		inputs = decl != nil && len(src.ownInputs(decl)) != 0
	}
	plan := copyPlan{
		reason: r, results: obj.Signature().Results(), inputs: inputs,
		borrow: g.rule || retryBorrow(err), write: g.rule || retryWrites(err),
		localOrder: g.rule || localMapOrder(err), sharedOrder: g.rule && sharedMapOrder(err),
	}
	for decision := range plan.decisions {
		if decision.skip != "" {
			continue
		}
		more := decision.more
		more.inputs = more.flat && inputs
		more.nils = more.flat && !g.errors.sources.recovers(obj, map[*types.Func]bool{})
		if more.flat && r.makes {
			// In a rule, unfold.go leaves less of the pointers, which is easier to prove.
			if p, err := g.unfoldedRoot(f); p != nil && err == nil {
				return p
			}
		}
		p, inside := g.lastCopy(f, more, args)
		if p != nil && (g.unknown == nil || p.onlyPlainCalls()) {
			return p
		}
		plan.stays = plan.stays || inside
	}
	return nil
}

// The ordinary copy can also help with a local map whose type is unknown.
// The copy that shares captured variables can reach a loop in a callee.
func localMapOrder(err error) bool {
	return errors.Is(err, errMapRange) || errors.Is(err, errLoopMap) || errors.Is(err, errLocalMap)
}

func sharedMapOrder(err error) bool {
	return errors.Is(err, errMapRange) || errors.Is(err, errCalleeRange) || errors.Is(err, errLoopMap)
}

// samePointers reports whether two results can be one pointer. The copy with
// chains would return two equal structs, and the caller could not see that a
// change of one shows in the other.
func samePointers(results *types.Tuple) bool {
	for i := range results.Len() {
		for j := range i {
			if plainPointer(results.At(i).Type()) && types.Identical(results.At(i).Type(), results.At(j).Type()) {
				return true
			}
		}
	}
	return false
}

// lastCopy also reports whether an expression in the copy calls a function that
// gets the address of a local struct.
func (g *graph) lastCopy(f *ssa.Function, more moreCopies, args []types.Type) (*Program, bool) {
	other, elements, err := g.specialized(f, true, more, args, false)
	if other == nil || err != nil {
		return nil, elements.stays
	}
	p, err := g.lowerCopy(f, other, elements, true, more, args)
	if err != nil && g.unknown == nil {
		g.plainCalls = g.plainCalls || errors.Is(err, errPlainCall)
	}
	if err != nil || elements.check(p, f.Prog.Fset) != nil {
		return nil, elements.stays
	}
	elements.record(p)
	if len(args) != 0 {
		p.TypeArgs = typeNames(args)
	}
	return p, false
}

// writtenSlices finds the local variables whose elements body changes or takes
// the address of.
func writtenSlices(info *types.Info, body *ast.BlockStmt) map[types.Object]bool {
	out := map[types.Object]bool{}
	add := func(e ast.Expr) {
		if root, path := partPath(info, e); len(path) != 0 && path[0].field == nil {
			out[info.Uses[root]] = true
		}
	}
	ast.Inspect(body, func(n ast.Node) bool {
		switch x := n.(type) {
		case *ast.AssignStmt:
			for _, e := range x.Lhs {
				add(e)
			}
		case *ast.IncDecStmt:
			add(x.X)
		case *ast.UnaryExpr:
			if x.Op == token.AND {
				add(x.X)
			}
		}
		return true
	})
	return out
}

// lendsAddress reports whether the call c passes the address of a variable that
// holds a struct.
func lendsAddress(info *types.Info, c *ast.CallExpr) bool {
	variable := func(e ast.Expr) bool {
		id, ok := ast.Unparen(e).(*ast.Ident)
		if !ok {
			return false
		}
		v, ok := info.Uses[id].(*types.Var)
		return ok && !isPointerType(v.Type()) && ownerType(v.Type()) != nil && !modeledElsewhere(ownerType(v.Type()))
	}
	if x, ok := ast.Unparen(c.Fun).(*ast.SelectorExpr); ok {
		if sel := info.Selections[x]; sel != nil && sel.Kind() == types.MethodVal && isPointerType(sel.Obj().(*types.Func).Signature().Recv().Type()) && variable(x.X) {
			return true
		}
	}
	return slices.ContainsFunc(c.Args, func(a ast.Expr) bool {
		x, ok := ast.Unparen(a).(*ast.UnaryExpr)
		return ok && x.Op == token.AND && variable(x.X)
	})
}

// lendsLocal reports whether the call e of v passes the address of a variable of
// the copy to a function of the same module.
func (u *copyUnit) lendsLocal(v *functionValue, e *ast.CallExpr) bool {
	if v.code.lit == nil && (v.code.fn == nil || !sameModule(u.pkg.pkg, v.code.fn.Pkg())) {
		return false
	}
	if v.keepsAddress() {
		return true
	}
	pointee := func(a ast.Expr) bool {
		id, ok := ast.Unparen(a).(*ast.Ident)
		return ok && u.pointees[u.src.info.Uses[id]] != nil
	}
	if x, ok := ast.Unparen(e.Fun).(*ast.SelectorExpr); ok && v.code.fn != nil && v.code.fn.Signature().Recv() != nil && pointee(x.X) {
		return true
	}
	return slices.ContainsFunc(e.Args, func(a ast.Expr) bool {
		switch a := ast.Unparen(a).(type) {
		case *ast.UnaryExpr:
			id, ok := ast.Unparen(a.X).(*ast.Ident)
			return ok && a.Op == token.AND && ownerType(u.src.info.TypeOf(id)) != nil
		case *ast.Ident:
			return pointee(a)
		case *ast.CallExpr:
			return u.targets[a] != nil
		}
		return false
	})
}

// plainCalls are the names of functions that get no pointer from the code and
// return none. The copies above can call them although their answers come from
// outside. With any other such call, the address of a local struct could get to
// code that Vergo does not know.
var plainCalls = []string{randomPackage, "time.Now", "time.Since", "time.Until", "time.Sleep", "os.Getenv", "os.LookupEnv"}

func (p *Program) onlyPlainCalls() bool {
	return !p.NonNilInputs && !slices.ContainsFunc(p.UnknownCalls(), func(name string) bool {
		return !isRandom(name) && !slices.Contains(plainCalls, name)
	})
}

// A copy with the code of its options often has that code several times, for
// example because one function applies all options to see what one of them set.
// The model of a path that has already compared t with 0 does not compare it
// again. Without this, a few options with conditions of their own make a model
// that is too large to prove anything about.

// repeats reports whether l looks for conditions that a path has already tested.
// The values of a condition cannot change if the model has no memory.
func (l *lowering) repeats() bool {
	return l.graph != nil && l.graph.inlined && l.joins == nil && l.store == nil && l.fold == nil && !l.p.Writable && !l.p.hasMemory()
}

// taken returns the side of a branch that the path has to take, if it knows it.
func (l *lowering) taken(cond *Expr) (yes, known bool) {
	if !l.repeats() {
		return false, false
	}
	for _, f := range l.facts {
		if reflect.DeepEqual(f.flag, cond) {
			return f.nonNil, true
		}
	}
	return false, false
}
