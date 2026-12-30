package core

import (
	"go/ast"
	"go/token"
	"go/types"
	"reflect"
	"slices"
	"strings"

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
	inputs bool // It copies the structs behind the pointers that a rule gets, see own_pointers.go.
	nils   bool // It can panic earlier than Go, see madePointer.
	orders bool // Loops over a parameter with a map have no order either, see any_order.go.
	shares bool // Literals for code from outside share the variables around them, see allHanded.
}

// help reports whether such a copy can differ from the original.
func (m moreCopies) help(r copyReason) bool {
	return m.flat && r.lends || m.writes && r.writes || m.inputs || m.orders
}

// lastRoot tries these copies. It returns nil if none helps. A scan looks at many
// functions, so err, which says why f has no model, has to be about such code. The
// error of a rule can come from another function.
func (g *graph) lastRoot(f *ssa.Function, args []types.Type, err error) *Program {
	about := func(problems ...string) bool {
		return g.rule || slices.ContainsFunc(problems, func(p string) bool { return strings.Contains(err.Error(), p) })
	}
	lent := about("unsupported local storage", "local struct", "unsupported receiver", "through a pointer", "something else may reach")
	written := about("store to ", "live value at loop header", "something else may reach")
	obj, ok := f.Object().(*types.Func)
	if !ok || g.errors.sources == nil || g.linked || g.unknown != nil || g.owned {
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
	overMaps := about(rangeOther, rangeTwice, "map payload", "local map type")
	for _, more := range []moreCopies{{flat: true}, {writes: true}, {flat: true, writes: true}, {orders: true}} {
		if more.orders && !(overMaps && r.orders) || more.flat && !(lent && (r.lends || inputs)) || more.writes && !(written && r.writes) {
			continue
		}
		more.inputs = more.flat && inputs
		more.nils = more.flat && !g.errors.sources.recovers(obj, map[*types.Func]bool{})
		if more.flat && r.makes {
			// In a rule, unfold.go leaves less of the pointers, which is easier to prove.
			if p, err := g.unfoldedRoot(f); p != nil && err == nil {
				return p
			}
		}
		if p := g.lastCopy(f, more, args); p != nil {
			return p
		}
	}
	if g.rule && ordered(err) {
		return g.lastCopy(f, moreCopies{orders: true, shares: true}, args)
	}
	return nil
}

// ordered reports whether err can be about a loop over a map that is not a
// parameter, or about two loops over one.
func ordered(err error) bool {
	return slices.ContainsFunc([]string{rangeOther, rangeTwice, rangeInCallee, "unsupported loop map payload"}, func(s string) bool { return strings.Contains(err.Error(), s) })
}

func (g *graph) lastCopy(f *ssa.Function, more moreCopies, args []types.Type) *Program {
	other, elements, err := g.specialized(f, true, more, args, false)
	if other == nil || err != nil {
		return nil
	}
	p, err := g.lowerCopy(f, other, elements, true, more, args)
	if err != nil || elements.check(p, f.Prog.Fset) != nil {
		return nil
	}
	elements.record(p)
	if len(args) != 0 {
		p.TypeArgs = typeNames(args)
	}
	return p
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
		}
		return false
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
