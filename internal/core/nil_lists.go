package core

import (
	"errors"
	"go/token"
	"go/types"
	"maps"
	"reflect"
	"slices"
	"strconv"
	"strings"

	"golang.org/x/tools/go/ssa"
)

// The model of a slice or a map is a list, which does not say whether it is nil.
// If code compares one with nil, Vergo follows the value back to where it comes
// from: to parameters, to the results of calls and to struct fields. Each of these
// then holds a struct of two parts in place of the list. Made says that the value
// is not nil. An empty list with Made false is nil. A list with elements never is,
// whatever Made says, so every value of the struct means something.
//
// In a function body, the path knows Made for each value that such a comparison
// can depend on, or does not know it. Vergo refuses the function if it would need
// one that it does not know. A place that nobody listed gets a plain list where the
// model needs the struct, which Validate rejects.
//
// Vergo uses this model only for a function that has no other.

const (
	nilListName = "NilList"
	nilMapName  = "NilMap"

	nilMade  = 0
	nilItems = 1

	NilListsAssumptionKey = "nil_lists"
	NilListsAssumption    = "Where the checked code compares a list or a map with nil, the model also says whether it is nil, which is when Made is false and there are no elements. Everywhere else, nil and empty ones have the same observations."

	nilSlice   = "comparison of a slice with nil, which the model cannot tell from an empty slice"
	nilMap     = "comparison of a map with nil, which the model cannot tell from an empty map"
	nilUnknown = "slice or map that goes to a comparison with nil, and that the model cannot tell from an empty one"

	// How many functions Vergo follows values through.
	nilWork = 2000
)

// nilPlan lists the places that say whether a slice or a map is nil.
type nilPlan struct {
	values  map[ssa.Value]bool // what a comparison can depend on, with parameters
	results map[*ssa.Function]map[int]bool
	fields  map[string]map[int]bool // by the key of the struct
}

// missed explains a place that got a plain list.
func (n *nilPlan) missed(err error) error {
	if n != nil && (strings.Contains(err.Error(), "."+nilListName) || strings.Contains(err.Error(), "."+nilMapName)) {
		return errors.New(nilUnknown)
	}
	return err
}

func (n *nilPlan) value(v ssa.Value) bool { return n != nil && n.values[v] }

func (n *nilPlan) result(f *ssa.Function, i int) bool { return n != nil && n.results[f][i] }

func (n *nilPlan) field(key string, i int) bool { return n != nil && n.fields[key][i] }

// nilOf is the key in bindings of whether a slice or a map is not nil. See made.
type nilOf struct{ ssa.Value }

// nilSet says that a path has split for the instruction that it comes to.
type nilSet struct{ ssa.Value }

func nilable(t types.Type) bool {
	switch types.Unalias(t).Underlying().(type) {
	case *types.Slice, *types.Map:
		return true
	}
	return false
}

// nilPair returns the schema of a slice or a map with schema t that can be nil.
func (l *lowering) nilPair(t string) string {
	r := Record{Name: nilListName, Fields: []Field{{"Made", "bool"}, {"Items", t}}}
	if isMap(t) {
		r.Name = nilMapName
	} else if !isSequence(t) {
		return t
	}
	if l.p.Records == nil {
		l.p.Records = map[string]Record{}
	}
	key := "record:" + t + "." + r.Name
	l.p.Records[key] = r
	return key
}

func (p *Program) isNilPair(t string) bool {
	r := p.Records[t]
	return (r.Name == nilListName || r.Name == nilMapName) && len(r.Fields) == 2 && t == "record:"+r.Fields[nilItems].Type+"."+r.Name
}

// nilItemsOf returns the slice or map that e is the elements of, or e itself.
func (p *Program) nilItemsOf(e *Expr) *Expr {
	if e.Op == "field" && e.ID == nilItems && len(e.Args) == 1 && e.Args[0] != nil && p.isNilPair(e.Args[0].Type) {
		return e.Args[0]
	}
	return e
}

// NilPair reports whether t is the schema of a slice or a map that can be nil, and
// returns the schema of its elements.
func (p *Program) NilPair(t string) (items string, ok bool) {
	if !p.isNilPair(t) && !p.heldMap(t) {
		return "", false
	}
	return p.Records[t].Fields[nilItems].Type, true // The layout of heldMapLayout is the same.
}

func (p *Program) hasNilPairs() bool {
	for t := range p.Records {
		if p.isNilPair(t) {
			return true
		}
	}
	return slices.ContainsFunc(p.Callees, (*Program).hasNilPairs)
}

// asksNil reports whether err says that the model has no nil.
func asksNil(err error) bool {
	s := err.Error()
	return strings.Contains(s, nilSlice) || strings.Contains(s, nilMap)
}

// withNils lowers f again in the model above. err says why the others failed.
func (g *graph) withNils(f *ssa.Function, err error, args ...types.Type) (*Program, error) {
	if !*g.askedNil && !asksNil(err) {
		return nil, err
	}
	h := g.fresh()
	h.rule, h.nilLists = g.rule, true
	p, other := h.root(f, args...)
	if other == nil {
		return p, nil
	}
	if asksNil(err) && !asksNil(other) {
		return nil, other // It got past the comparison.
	}
	return nil, err
}

// newNilPlan follows the values that the code of root compares with nil. It
// returns nil if there are none.
func newNilPlan(root *ssa.Function) *nilPlan {
	code := nilCode(root)
	n := &nilPlan{values: map[ssa.Value]bool{}, results: map[*ssa.Function]map[int]bool{}, fields: map[string]map[int]bool{}}
	calls := map[*ssa.Function][]*ssa.Call{}
	stores := map[string][]ssa.Value{} // by struct and field
	place := func(key string, i int) string { return key + " " + strconv.Itoa(i) }
	var work []ssa.Value
	for _, f := range code {
		for inst := range instructions(f) {
			switch v := inst.(type) {
			case *ssa.BinOp:
				if x := comparedWithNil(v); x != nil {
					work = append(work, x)
				}
			case *ssa.Call:
				if g := bodyOf(v.Call.StaticCallee()); g != nil {
					calls[g] = append(calls[g], v)
				}
			case *ssa.Store:
				if a, ok := v.Addr.(*ssa.FieldAddr); ok && nilable(v.Val.Type()) {
					at := place(recordKey(derefType(a.X.Type())), a.Field)
					stores[at] = append(stores[at], v.Val)
				}
			}
		}
	}
	if len(work) == 0 {
		return nil
	}
	mark := func(m map[int]bool, i int) (map[int]bool, bool) {
		if m[i] {
			return m, false
		}
		if m == nil {
			m = map[int]bool{}
		}
		m[i] = true
		return m, true
	}
	field := func(t types.Type, i int) {
		key := recordKey(t)
		m, added := mark(n.fields[key], i)
		if n.fields[key] = m; added {
			work = append(work, stores[place(key, i)]...)
		}
	}
	result := func(c *ssa.Call, i int) {
		f := bodyOf(c.Call.StaticCallee())
		if f == nil || !plainCallee(f) {
			return
		}
		m, added := mark(n.results[f], i)
		if n.results[f] = m; !added {
			return
		}
		for inst := range instructions(f) {
			if r, ok := inst.(*ssa.Return); ok {
				work = append(work, r.Results[i])
			}
		}
	}
	for len(work) != 0 {
		v := work[len(work)-1]
		work = work[:len(work)-1]
		if n.values[v] || !nilable(v.Type()) {
			continue
		}
		if p, ok := v.(*ssa.Parameter); ok && p.Parent() != root && !plainCallee(p.Parent()) {
			continue
		}
		n.values[v] = true
		switch v := v.(type) {
		case *ssa.Parameter:
			i := slices.Index(v.Parent().Params, v)
			for _, c := range calls[v.Parent()] {
				if i < len(c.Call.Args) {
					work = append(work, c.Call.Args[i])
				}
			}
		case *ssa.Phi:
			work = append(work, v.Edges...)
		case *ssa.ChangeType:
			work = append(work, v.X)
		case *ssa.Slice:
			work = append(work, v.X)
		case *ssa.Call:
			if b, ok := v.Call.Value.(*ssa.Builtin); ok && b.Name() == "append" {
				work = append(work, v.Call.Args...) // See appended for the second.
				continue
			}
			if standsFor(bodyOf(v.Call.StaticCallee())) != "" {
				work = append(work, v.Call.Args[0]) // A sorted list is nil if it was.
				continue
			}
			result(v, 0)
		case *ssa.Extract:
			if c, ok := v.Tuple.(*ssa.Call); ok {
				result(c, v.Index)
			}
		case *ssa.UnOp:
			if a, ok := v.X.(*ssa.FieldAddr); ok && v.Op == token.MUL {
				field(derefType(a.X.Type()), a.Field)
			}
		case *ssa.Field:
			field(v.X.Type(), v.Field)
		}
	}
	return n
}

// comparedWithNil returns the slice or the map that v compares with nil.
func comparedWithNil(v *ssa.BinOp) ssa.Value {
	switch {
	case v.Op != token.EQL && v.Op != token.NEQ || !nilable(v.X.Type()):
		return nil
	case nilConstant(v.Y):
		return v.X
	case nilConstant(v.X):
		return v.Y
	}
	return nil
}

// bodyOf returns the function whose body f has.
func bodyOf(f *ssa.Function) *ssa.Function {
	if f != nil && f.Origin() != nil {
		return f.Origin()
	}
	return f
}

// plainCallee reports whether the calls of f pass its arguments as they are. A
// function literal gets them in another way, and a sort function has no body here.
func plainCallee(f *ssa.Function) bool { return f.Parent() == nil && standsFor(f) == "" }

// nilCode lists the functions that root can call.
func nilCode(root *ssa.Function) (code []*ssa.Function) {
	seen := map[*ssa.Function]bool{}
	var visit func(f *ssa.Function)
	visit = func(f *ssa.Function) {
		f = bodyOf(f)
		if f == nil || seen[f] || len(seen) >= nilWork {
			return
		}
		if seen[f] = true; f.Pkg == nil {
			return
		}
		buildBody(f)
		code = append(code, f)
		for inst := range instructions(f) {
			switch v := inst.(type) {
			case ssa.CallInstruction:
				visit(v.Common().StaticCallee())
			case *ssa.MakeClosure:
				visit(v.Fn.(*ssa.Function))
			}
		}
	}
	visit(root)
	return code
}

// made returns whether slice or map v is not nil, as far as a list without
// elements goes. It returns nil if the path does not know that.
func (l *lowering) made(env bindings, v ssa.Value) *Expr {
	if nilConstant(v) {
		return boolLiteral(false)
	}
	if e := env[nilOf{v}]; e != nil {
		return e
	}
	if e := l.plainValue(env, v); e != nil && l.p.isNilPair(e.Type) {
		return l.field(e, nilMade)
	}
	return l.steadyMade(env, v)
}

// madeHere returns what made is for a value that is never nil, or that gets its
// memory in a way that says so. Such a value is the same in each pass of a loop.
func (l *lowering) madeHere(v ssa.Value) (made, known bool) {
	if _, slice := v.Type().Underlying().(*types.Slice); slice {
		if c := l.choice(v); c != nil && c.key == nil && !c.other.opaque {
			return c.other.set, true // From the declaration of a package variable.
		}
	}
	switch v := v.(type) {
	case *ssa.Const:
		return false, v.IsNil()
	case *ssa.MakeSlice:
		return true, true
	case *ssa.MakeMap:
		return true, l.cloned(v) == nil
	case *ssa.Slice:
		_, array := v.X.Type().Underlying().(*types.Pointer)
		return true, array
	case *ssa.Convert:
		return true, true // From a string, as the language says.
	case *ssa.Call:
		switch mapHelper(v) {
		case copyKeys, copyValues, sortKeys, sortValues:
			return false, true // It starts from nil, as slices.Collect does.
		case madeKeys, madeValues:
			return true, true
		}
		return true, runeStand(v.Call.StaticCallee())
	}
	return false, false
}

// steadyMade finds made for a value that a loop changes, or that an earlier pass
// has left. It looks at all values that v can come from, and answers only if they
// agree.
func (l *lowering) steadyMade(env bindings, v ssa.Value) *Expr {
	seen := map[ssa.Value]bool{}
	var always, never, cut, grown bool
	var from *ssa.Parameter
	var visit func(v ssa.Value) bool
	visit = func(v ssa.Value) bool {
		if seen[v] {
			return true
		}
		seen[v] = true
		if made, known := l.madeHere(v); known {
			always, never = always || made, never || !made
			return true
		}
		switch v := v.(type) {
		case *ssa.Parameter:
			if from != nil && from != v {
				return false
			}
			from = v
			return true
		case *ssa.Phi:
			return !slices.ContainsFunc(v.Edges, func(e ssa.Value) bool { return !visit(e) })
		case *ssa.ChangeType:
			return visit(v.X)
		case *ssa.Slice:
			cut = true
			return visit(v.X)
		case *ssa.Call:
			x := l.appended(v)
			grown = true
			return x != nil && visit(x)
		}
		return false
	}
	if !visit(v) {
		return nil
	}
	switch {
	case from == nil && !never:
		return boolLiteral(true)
	case from == nil && !always && !(cut && grown):
		return boolLiteral(false)
	case from != nil && !always && !never && !cut:
		if e := env[from]; e != nil && e.Op == "field" && len(e.Args) == 1 && l.p.isNilPair(e.Args[0].Type) {
			return l.field(e.Args[0], nilMade)
		} else if e != nil && l.p.isNilPair(e.Type) {
			return l.field(e, nilMade)
		}
	}
	return nil
}

// appended returns the value that says whether the result of an append, or of a
// sort, is nil if it has no elements. It returns nil if v is no such call, or if Vergo wrote it in
// place of code that differs in this.
func (l *lowering) appended(v *ssa.Call) ssa.Value {
	if standsFor(bodyOf(v.Call.StaticCallee())) != "" {
		return v.Call.Args[0]
	}
	b, ok := v.Call.Value.(*ssa.Builtin)
	if !ok || b.Name() != "append" || len(v.Call.Args) != 2 {
		return nil
	}
	base, tail := v.Call.Args[0], v.Call.Args[1]
	if nilConstant(tail) {
		return nil // See reserved_capacity.go.
	}
	if nilConstant(base) && l.errors.sources.keepsNil[v.Pos()] {
		return tail // See generic_copies.go, text_runes.go and handed_back.go.
	}
	return base
}

// nilStep finds out whether the value of the next instruction is nil. It splits
// the path if that depends on whether another one is.
func (l *lowering) nilStep(b *ssa.BasicBlock, j int, env bindings, checks []*Expr, stores []ReceiverStore) (*Node, bool, error) {
	v, ok := b.Instrs[j].(ssa.Value)
	if !ok {
		return nil, false, nil
	}
	if c, ok := v.(*ssa.BinOp); ok {
		x := comparedWithNil(c)
		if x == nil {
			return nil, false, nil
		}
		items, made := l.value(env, x), l.made(env, x)
		if items == nil {
			items = l.newMap(env, x)
		}
		if items == nil || made == nil {
			return nil, false, nil // The comparison itself fails.
		}
		n, err := l.splitMade(b, j, made, env, checks, stores, func(path bindings, made bool) int {
			if path[v] = boolLiteral(c.Op == token.NEQ); !made {
				path[v] = hasItems(items, c.Op == token.NEQ)
				if some := hasItems(items, true); hasError(l.facts, some, true) {
					path[v] = boolLiteral(c.Op == token.NEQ)
				} else if hasError(l.facts, some, false) {
					path[v] = boolLiteral(c.Op != token.NEQ)
				}
			}
			return j + 1
		})
		return n, true, err
	}
	if !l.nils.value(v) {
		return nil, false, nil
	}
	if env[nilSet{v}] != nil {
		delete(env, nilSet{v})
		return nil, false, nil
	}
	delete(env, nilOf{v}) // A loop can keep it from an earlier pass.
	if made, known := l.madeHere(v); known {
		env[nilOf{v}] = boolLiteral(made)
		return nil, false, nil
	}
	switch v := v.(type) {
	case *ssa.ChangeType:
		l.setMade(env, v, l.made(env, v.X))
	case *ssa.Call:
		if x := l.appended(v); x != nil {
			l.setMade(env, v, l.made(env, x))
		}
	case *ssa.Slice:
		// An empty part of a slice with elements is not nil.
		items, made := l.value(env, v.X), l.made(env, v.X)
		if items == nil || made == nil {
			break
		}
		if made.Op == "const" && made.Value == "true" {
			env[nilOf{v}] = made
			break
		}
		n, err := l.splitMade(b, j, made, env, checks, stores, func(path bindings, made bool) int {
			path[nilSet{v}], path[nilOf{v}] = boolLiteral(true), boolLiteral(true)
			if !made {
				path[nilOf{v}] = hasItems(items, true)
			}
			return j
		})
		return n, true, err
	}
	return nil, false, nil
}

func (l *lowering) setMade(env bindings, v ssa.Value, made *Expr) {
	if delete(env, nilOf{v}); made != nil {
		env[nilOf{v}] = made
	}
}

// splitMade goes on at the instruction that next returns, on one path for each
// value that made can have.
func (l *lowering) splitMade(b *ssa.BasicBlock, j int, made *Expr, env bindings, checks []*Expr, stores []ReceiverStore, next func(bindings, bool) int) (*Node, error) {
	for _, is := range []bool{false, true} {
		if hasError(l.facts, made, is) {
			made = boolLiteral(is) // The path has tested it before.
		}
	}
	if made.Op == "const" {
		path := maps.Clone(env)
		return l.walkTail(b, next(path, made.Value == "true"), path, checks, stores)
	}
	if !l.work.charge(1+len(b.Instrs)-j, maxIRSize) {
		return nil, l.fail(b.Instrs[j], "excessive path expansion")
	}
	return walkBranch(&Node{Checks: checks, ReceiverStores: stores}, made, env, maps.Clone[bindings], func(path bindings, edge int) (*Node, error) {
		facts := l.facts
		defer func() { l.facts = facts }()
		l.facts = append(slices.Clip(facts), errorFact{made, edge == 0})
		return l.walkTail(b, next(path, edge == 0), path, nil, nil)
	})
}

// learnItems adds whether a list or a map has elements, if cond says so.
func learnItems(facts []errorFact, cond *Expr, yes bool) []errorFact {
	if cond == nil || len(cond.Args) != 2 {
		return facts
	}
	for _, some := range []bool{false, true} {
		length := cond.Args[0]
		if some {
			length = cond.Args[1]
		}
		if length != nil && length.Op == "len" && len(length.Args) == 1 && reflect.DeepEqual(cond, hasItems(length.Args[0], some)) {
			return append(slices.Clip(facts), errorFact{hasItems(length.Args[0], true), yes == some})
		}
	}
	return facts
}

// hasItems reports whether a list has elements, or that it has none.
func hasItems(items *Expr, some bool) *Expr {
	length, zero := &Expr{Op: "len", Type: "int", Args: []*Expr{items}}, &Expr{Op: "const", Type: "int", Value: "0"}
	if items.Op == "const" && items.Value == "[]" {
		return boolLiteral(!some)
	}
	if some {
		return &Expr{Op: "<", Type: "bool", Args: []*Expr{zero, length}}
	}
	return &Expr{Op: "==", Type: "bool", Args: []*Expr{length, zero}}
}

// withNil turns x, the model of v, into a value of schema t if t says whether v is
// nil. It returns nil if the path does not know that.
func (l *lowering) withNil(env bindings, v ssa.Value, x *Expr, t string) *Expr {
	if x == nil || x.Type == t || !l.p.isNilPair(t) {
		return x
	}
	if whole := l.plainValue(env, v); whole != nil && whole.Type == t {
		return whole
	}
	made := l.made(env, v)
	if made == nil || l.p.Records[t].Fields[nilItems].Type != x.Type {
		return nil
	}
	return &Expr{Op: "struct", Type: t, Args: []*Expr{made, x}}
}

// storedWithNil is withNil for a store to the field at addr.
func (l *lowering) storedWithNil(env bindings, v *ssa.Store, x *Expr) (*Expr, error) {
	a, ok := v.Addr.(*ssa.FieldAddr)
	if !ok || x == nil || l.nils == nil || !l.nils.field(recordKey(l.resolve(derefType(a.X.Type()))), a.Field) {
		return x, nil
	}
	e := l.withNil(env, v.Val, x, l.nilPair(l.argument(v.Val.Type())))
	if e == nil {
		return nil, l.fail(v, nilUnknown)
	}
	return e, nil
}
