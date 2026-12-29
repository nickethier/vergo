package core

import (
	"go/ast"
	"go/token"
	"go/types"
	"slices"
)

// Code often keeps a pointer to an element in a variable and calls methods on it:
//
//	a := &b.accounts[i]
//	a.Take(n)
//
// The copy keeps i instead and uses b.accounts[i] wherever the original uses a, so
// the rules of slice_elements.go apply to each call. This is only right if
// b.accounts keeps its slice as long as the code can use a. partKeeper looks for
// anything in the scope of a that could give it another one.

// elementPointer returns the variable that x defines as a pointer to a part of a
// struct or to an element of a slice, and the path to it. It returns nil if a
// function does not get the pointer, because then no copy is needed, and if
// Vergo cannot tell that the path keeps its meaning.
func (src *packageSource) elementPointer(decl ast.Node, x *ast.AssignStmt) (*types.Var, *ast.Ident, []partStep) {
	if x.Tok != token.DEFINE || len(x.Lhs) != 1 || len(x.Rhs) != 1 {
		return nil, nil, nil
	}
	info := src.info
	id, ok := x.Lhs[0].(*ast.Ident)
	if !ok {
		return nil, nil, nil
	}
	v, _ := info.Defs[id].(*types.Var)
	e, address := partAddress(x.Rhs[0])
	if v == nil || !address || ownerType(info.TypeOf(e)) == nil || isPointerType(info.TypeOf(e)) || modeledElsewhere(ownerType(info.TypeOf(e))) {
		return nil, nil, nil
	}
	root, path := partPath(info, e)
	if !slices.ContainsFunc(path, func(s partStep) bool { return s.field == nil }) {
		return nil, nil, nil
	}
	if uses := src.variableUses(decl); uses.assigned[v] != 1 || uses.shared[v] || uses.captured[v] {
		return nil, nil, nil
	}
	lent, fixed := false, true
	keeps := &partKeeper{src: src, path: path[:slices.IndexFunc(path, func(s partStep) bool { return s.field == nil })+1], seen: map[*types.Func]bool{}}
	end := v.Parent().End()
	ast.Inspect(decl, func(n ast.Node) bool {
		if n == nil || !fixed || n.End() <= x.End() || n.Pos() >= end {
			return false
		}
		if n.Pos() < x.End() {
			return true // It is around the definition.
		}
		if c, ok := n.(*ast.CallExpr); ok {
			lent = lent || getsPointer(info, c, v)
		}
		fixed = !keeps.replaces(n, info.Uses[root])
		return true
	})
	if !lent || !fixed {
		return nil, nil, nil
	}
	return v, root, path
}

// getsPointer reports whether c calls a method on the pointer v or passes it.
func getsPointer(info *types.Info, c *ast.CallExpr, v *types.Var) bool {
	is := func(e ast.Expr) bool {
		id, ok := ast.Unparen(e).(*ast.Ident)
		return ok && info.Uses[id] == v
	}
	if x, ok := ast.Unparen(c.Fun).(*ast.SelectorExpr); ok && info.Selections[x] != nil && info.Selections[x].Kind() == types.MethodVal && is(x.X) {
		return true
	}
	return slices.ContainsFunc(c.Args, is)
}

// partKeeper looks for code that could give a slice or a struct on a path another
// value. The path ends with an element of that slice.
type partKeeper struct {
	src  *packageSource
	path []partStep
	seen map[*types.Func]bool
}

// replaces reports whether the statement or expression n itself could do so. The
// code in n is looked at on its own. The path starts at the variable root, or
// at any variable if root is nil.
func (k *partKeeper) replaces(n ast.Node, root types.Object) bool {
	info := k.src.info
	writes := func(e ast.Expr) bool {
		switch x := ast.Unparen(e).(type) {
		case nil:
			return false
		case *ast.Ident:
			return root != nil && info.Uses[x] == root
		case *ast.SelectorExpr:
			return slices.ContainsFunc(k.path, func(s partStep) bool { return s.field != nil && s.field == info.Uses[x.Sel] })
		case *ast.IndexExpr:
			return false // The path leads to a variable or a field, and to an element only at its end.
		}
		return true
	}
	switch x := n.(type) {
	case *ast.AssignStmt:
		return slices.ContainsFunc(x.Lhs, writes)
	case *ast.IncDecStmt:
		return writes(x.X)
	case *ast.RangeStmt:
		return x.Tok == token.ASSIGN && (x.Key != nil && writes(x.Key) || x.Value != nil && writes(x.Value))
	case *ast.UnaryExpr:
		if x.Op == token.AND {
			_, literal := ast.Unparen(x.X).(*ast.CompositeLit)
			return !literal && writes(x.X)
		}
	case *ast.DeferStmt, *ast.GoStmt, *ast.FuncLit, *ast.LabeledStmt, *ast.SendStmt, *ast.SelectStmt:
		return true
	case *ast.CallExpr:
		return k.replacedBy(x)
	}
	return false
}

// replacedBy reports whether the call c could do so. The types of what it gets
// often show that it cannot. Otherwise the code of the function has to.
func (k *partKeeper) replacedBy(c *ast.CallExpr) bool {
	info := k.src.info
	if info.Types[c.Fun].IsType() {
		return false
	}
	fun := ast.Unparen(c.Fun)
	if id, ok := fun.(*ast.Ident); ok {
		if _, ok := info.Uses[id].(*types.Builtin); ok {
			return false // It changes at most elements.
		}
	}
	f := staticFunction(info, fun)
	if f == nil || f.Signature().TypeParams().Len() != 0 {
		return true
	}
	held := types.Type(types.NewSlice(k.path[len(k.path)-1].elem))
	leads := func(t types.Type) bool { return t == nil || leadsTo(t, held, map[types.Type]bool{}) }
	found := slices.ContainsFunc(c.Args, func(e ast.Expr) bool { return leads(info.TypeOf(e)) })
	if x, ok := fun.(*ast.SelectorExpr); ok && info.Selections[x] != nil {
		if info.Selections[x].Kind() != types.MethodVal || types.IsInterface(info.TypeOf(x.X)) {
			return true
		}
		t := info.TypeOf(x.X)
		if isPointerType(f.Signature().Recv().Type()) && !isPointerType(t) {
			t = types.NewPointer(t) // Go takes the address.
		}
		found = found || leads(t)
	}
	if !found || k.seen[f] {
		return false
	}
	k.seen[f] = true // The result for f covers the calls of f in itself.
	decl := k.src.decls[f]
	if decl == nil {
		return true
	}
	ast.Inspect(decl.Body, func(n ast.Node) bool {
		found = found && (n == nil || !k.replaces(n, nil))
		return found
	})
	return !found
}

// keepsElement replaces the definition of a pointer to an element by one of its
// index, and lets part follow the pointer.
func (u *copyUnit) keepsElement(s ast.Stmt) ([]ast.Stmt, bool) {
	x, ok := s.(*ast.AssignStmt)
	if !ok || len(u.subst) != 0 {
		return nil, false
	}
	v, root, path := u.src.elementPointer(u.decl, x)
	if v == nil {
		return nil, false
	}
	p := u.part(root, path)
	if p == nil || p.element() < 0 {
		return nil, false
	}
	pos := x.Pos()
	i := p.element()
	at := p.path[i].index
	index := types.NewVar(pos, u.pkg.pkg, "at", at.typ)
	u.owned[index] = true
	set := &ast.AssignStmt{Lhs: []ast.Expr{u.c.definition(index)}, TokPos: pos, Tok: token.DEFINE, Rhs: []ast.Expr{at.expr()}}
	p.path[i].index = u.captured(index)
	u.parts[v] = p
	if !u.c.element.IsValid() {
		u.c.element = pos
	}
	// Go checks the index here, also if nothing uses the pointer later.
	set.Lhs, set.Rhs = append(set.Lhs, &ast.Ident{NamePos: pos, Name: "_"}), append(set.Rhs, u.c.partPointer(&structPart{p.owner, withIndex(p.path, i, at)}, pos))
	return []ast.Stmt{set}, true
}

func withIndex(path []partStep, i int, at capture) []partStep {
	path = slices.Clone(path)
	path[i].index = at
	return path
}
