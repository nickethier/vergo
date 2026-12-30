package core

import (
	"go/ast"
	"go/token"
	"go/types"
	"slices"
)

// A slice can hold structs whose methods change them, as in
//
//	func (b *Bank) Deposit(i, n int) { b.accounts[i].Add(n) }
//
// Add gets a pointer to an element. The copy of Add gets b and i instead, and
// uses b.accounts[i] wherever the original uses its receiver, see struct_parts.go.
// A slice in a local variable first moves to a struct, see shared_state.go. The
// stores of the copy are then those of held_slices.go, with the same checks for
// other slices that may share the memory.
//
// A pointer to an element stays the same when b.accounts gets another slice, but
// b.accounts[i] does not. The copy is therefore only right if b.accounts keeps
// its slice from the time that Go takes the address until the call returns:
//
//   - The copy itself has no other way to b. checkElements rejects a call that
//     passes one, such as b, &b.accounts or a function.
//   - Go does not say if it takes the address before or after it calls the
//     functions in the arguments. checkElements rejects those that could reach
//     the slice, and followsIndexes an index that they could change.

// elementCalls is what the copies for one root do with pointers to elements.
type elementCalls struct {
	first     token.Pos         // the first call that gets one, if any
	refused   *instructionError // why a copy still has such a pointer, or nil
	shares    bool              // Literals can share variables, see allHanded.
	locks     bool              // The copies leave out calls of Lock and Unlock.
	slices    bool              // The copies have code of slice_sources.go.
	stays     bool              // see copier
	large     bool              // A copy with outlined branches would be smaller.
	variables []string          // package variables with functions, see function_tables.go
	reads     []string          // variables of Go's library that a copy lists by name, see library_stands.go
	print     copyPrint         // equal for equal copies
	failed    error             // why an equal copy has no model, if Vergo has tried one
	reserves  token.Pos         // a statement that moved a slice to larger memory, if any, see reserved_capacity.go
}

// record adds what the model leaves out to its assumptions.
func (c elementCalls) record(p *Program) {
	if c.locks {
		p.Erased |= erasedLocks
	}
	if c.slices {
		p.Erased |= erasedSlices
	}
	p.readsTables(slices.Concat(c.variables, c.reads))
}

// check rejects a model that changes elements of a slice argument. Code that
// stores to them without a method is rejected too, because the model cannot show
// the change to the caller.
func (c elementCalls) check(p *Program, fset *token.FileSet) error {
	if c.reserves.IsValid() && p.describesMemory() {
		return &instructionError{position: fset.PositionFor(c.reserves, false), code: "unsupported_operation", message: "a copy to larger memory in a function whose model describes memory", feature: FeatureCap}
	}
	if !c.first.IsValid() {
		return nil
	}
	s, err := p.sliceSummary(map[*Program]*sliceSummary{})
	if err != nil {
		return err
	}
	for at := range s.writes {
		if at.path == "" && !p.receiverPlace(at) {
			return &instructionError{position: fset.PositionFor(c.first, false), code: "unsupported_operation", message: "a pointer method changes an element of a slice argument, which belongs to the caller", feature: FeatureSlice}
		}
	}
	return nil
}

// elementPath is partPath for an element of a slice.
func elementPath(info *types.Info, x *ast.IndexExpr) (*ast.Ident, []partStep) {
	t := info.TypeOf(x.X)
	if t == nil {
		return nil, nil
	}
	s, ok := t.Underlying().(*types.Slice)
	if !ok {
		return nil, nil
	}
	step := partStep{elem: s.Elem(), at: x.Index}
	if id, ok := ast.Unparen(x.X).(*ast.Ident); ok {
		if v, ok := info.Uses[id].(*types.Var); ok && !v.IsField() {
			return id, []partStep{step}
		}
		return nil, nil
	}
	root, path := partPath(info, x.X)
	if len(path) == 0 {
		return nil, nil
	}
	return root, append(slices.Clip(path), step)
}

// elementSlices finds the slice variables of this copy that have an element whose
// address is passed to a function. It gives the first such call.
func (u *copyUnit) elementSlices() map[types.Object]token.Pos {
	info := u.src.info
	out := map[types.Object]token.Pos{}
	add := func(root *ast.Ident, path []partStep) {
		if len(path) != 0 && path[0].field == nil && len(u.subst) == 0 && !out[info.Uses[root]].IsValid() {
			out[info.Uses[root]] = root.Pos()
		}
	}
	_, body := u.source()
	ast.Inspect(body, func(n ast.Node) bool {
		if x, ok := n.(*ast.AssignStmt); ok {
			if v, root, path := u.src.elementPointer(u.decl, x); v != nil {
				add(root, path)
			}
		}
		if c, ok := n.(*ast.CallExpr); ok {
			if x, ok := ast.Unparen(c.Fun).(*ast.SelectorExpr); ok {
				add(partMethod(info, x))
			}
			for _, a := range c.Args {
				if a, ok := partAddress(a); ok && structPointer(types.NewPointer(info.TypeOf(a))) != nil {
					add(partPath(info, a))
				}
			}
		}
		return true
	})
	return out
}

// refuse notes why the copy keeps a pointer to an element. Lowering then rejects
// that pointer, and this reason explains it.
func (u *copyUnit) refuse(pos token.Pos, msg string) {
	if u.c.refused == nil {
		u.c.refused = &copyError{pos: pos, msg: msg}
	}
}

// followsIndexes reports whether each index in the path has the same value
// before and after other calls in its expression.
func (u *copyUnit) followsIndexes(path []partStep) bool {
	info := u.src.info
	for _, s := range path {
		if s.field != nil {
			continue
		}
		ok := true
		ast.Inspect(s.at, func(n ast.Node) bool {
			switch x := n.(type) {
			case *ast.CallExpr:
				ok = ok && isPlainCall(info, x)
			case *ast.FuncLit:
				ok = false
			case *ast.UnaryExpr:
				ok = ok && x.Op != token.AND && x.Op != token.ARROW
			case *ast.Ident:
				o := info.Uses[x]
				ok = ok && !u.uses.shared[o] && u.refs[o] == nil
			}
			return ok
		})
		if !ok {
			u.refuse(s.at.Pos(), "the index of an element whose address is taken calls a function or can be changed through a pointer; put it in a variable first")
			return false
		}
	}
	return true
}

// isPlainCall is true for a conversion, and for a built-in function that only
// looks at its arguments.
func isPlainCall(info *types.Info, c *ast.CallExpr) bool {
	if info.Types[c.Fun].IsType() {
		return true
	}
	id, ok := ast.Unparen(c.Fun).(*ast.Ident)
	if !ok {
		return false
	}
	b, ok := info.Uses[id].(*types.Builtin)
	return ok && slices.Contains([]string{"len", "cap", "min", "max"}, b.Name())
}

// indexed gives the steps of a path in the source their indexes in the copy.
func (u *copyUnit) indexed(path []partStep) []partStep {
	out := slices.Clone(path)
	for i, s := range out {
		if s.field == nil {
			out[i].index = capture{typ: u.src.info.TypeOf(s.at), expr: func() ast.Expr { return u.expr(s.at) }}
		}
	}
	return out
}

// oneElement rejects an element of a slice in an element. The model of a write
// covers one list.
func (u *copyUnit) oneElement(at *ast.Ident, p *structPart) *structPart {
	n := 0
	for _, s := range p.path {
		if s.field == nil {
			n++
		}
	}
	if n > 1 {
		u.refuse(at.Pos(), "a pointer to an element of a slice that is itself in an element of a slice")
		return nil
	}
	return p
}

// element returns the position in the path of the element that p leads through,
// or -1.
func (p *structPart) element() int {
	return slices.IndexFunc(p.path, func(s partStep) bool { return s.field == nil })
}

// checkElements rejects a call that gets a pointer to an element, if the slice
// that holds the element could be replaced before the call returns.
func (u *copyUnit) checkElements(v *functionValue, e *ast.CallExpr) {
	var held []types.Type // the types of the slices with the elements
	add := func(p *structPart) {
		if p == nil {
			return
		}
		if i := p.element(); i > 0 {
			t := p.path[i-1].typ()
			if leadsTo(p.path[i].elem, t, map[types.Type]bool{}) {
				u.refuse(e.Pos(), "an element of a slice, whose address is passed to a function, can lead to that slice")
				u.fail(e.Pos(), u.c.refused.msg)
			}
			held = append(held, t)
		}
	}
	pointers := 0
	for _, c := range v.captures {
		if c.part != nil {
			add(c.part)
			pointers++
		}
	}
	parts := map[ast.Expr]bool{}
	for _, a := range e.Args {
		if p := u.passed(a); p != nil {
			add(p)
			parts[a] = true
			pointers++
		}
	}
	if len(held) == 0 {
		return
	}
	if len(u.subst) != 0 {
		// The types here can have type parameters, which hide what a value leads to.
		u.refuse(e.Pos(), "a generic function passes the address of an element of a slice")
		u.fail(e.Pos(), u.c.refused.msg)
	}
	if pointers > 1 {
		u.refuse(e.Pos(), "a function gets a pointer to an element of a slice, and another pointer that may lead to the same memory")
		u.fail(e.Pos(), u.c.refused.msg)
	}
	info := u.src.info
	leads := func(t types.Type) bool {
		return t == nil || slices.ContainsFunc(held, func(s types.Type) bool { return leadsTo(t, s, map[types.Type]bool{}) })
	}
	stop := func(pos token.Pos, msg string) {
		u.refuse(pos, msg)
		u.fail(pos, msg)
	}
	const other = "a function gets a pointer to an element of a slice, and something else that can lead to the same slice"
	for _, c := range v.captures {
		if c.part == nil && leads(c.typ) {
			stop(e.Pos(), other)
		}
	}
	for _, a := range e.Args {
		if parts[a] {
			continue
		}
		if leads(info.TypeOf(a)) {
			stop(a.Pos(), other)
		}
		ast.Inspect(a, func(n ast.Node) bool {
			switch x := n.(type) {
			case *ast.FuncLit:
				stop(x.Pos(), "a function gets a pointer to an element of a slice, and an argument with a function literal")
			case *ast.CallExpr:
				if !isPlainCall(info, x) && !u.keepsSlices(x, leads) {
					stop(x.Pos(), "Go does not order this call and taking the address of an element of a slice; put the call in a statement of its own")
				}
			}
			return true
		})
	}
}

// keepsSlices reports whether the call c cannot replace the slices that leads
// describes. It can get a pointer to an element, which does not lead to them.
func (u *copyUnit) keepsSlices(c *ast.CallExpr, leads func(types.Type) bool) bool {
	info := u.src.info
	if staticFunction(info, callee(c)) == nil {
		return false
	}
	if x, ok := ast.Unparen(c.Fun).(*ast.SelectorExpr); ok {
		if sel := info.Selections[x]; sel != nil {
			if sel.Kind() != types.MethodVal || leads(sel.Obj().(*types.Func).Signature().Recv().Type()) {
				return false
			}
		}
	}
	return !slices.ContainsFunc(c.Args, func(a ast.Expr) bool { return leads(info.TypeOf(a)) })
}

// leadsTo reports whether code with a value of type t can replace a slice in a
// variable of type s: t has a pointer to a value that contains one, or something
// that can hide such a pointer.
func leadsTo(t, s types.Type, seen map[types.Type]bool) bool {
	if seen[t] {
		return false
	}
	seen[t] = true
	switch x := t.Underlying().(type) {
	case *types.Basic:
		return x.Kind() == types.UnsafePointer
	case *types.Pointer:
		return holdsType(x.Elem(), s) || leadsTo(x.Elem(), s, seen)
	case *types.Slice:
		return holdsType(x.Elem(), s) || leadsTo(x.Elem(), s, seen)
	case *types.Array:
		return leadsTo(x.Elem(), s, seen)
	case *types.Map:
		return leadsTo(x.Key(), s, seen) || holdsType(x.Elem(), s) || leadsTo(x.Elem(), s, seen)
	case *types.Struct:
		for f := range x.Fields() {
			if leadsTo(f.Type(), s, seen) {
				return true
			}
		}
		return false
	}
	return true
}

// holdsType reports whether a variable of type t has one of type s in its own
// memory. Conversions between pointers can change the name of a type.
func holdsType(t, s types.Type) bool {
	if types.Identical(t.Underlying(), s.Underlying()) {
		return true
	}
	switch x := t.Underlying().(type) {
	case *types.Struct:
		for f := range x.Fields() {
			if holdsType(f.Type(), s) {
				return true
			}
		}
	case *types.Array:
		return holdsType(x.Elem(), s)
	case *types.Basic, *types.Pointer, *types.Slice, *types.Map, *types.Chan, *types.Signature, *types.Interface:
		return false
	}
	return false
}
