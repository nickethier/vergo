package core

import (
	"go/ast"
	"go/token"
	"go/types"
	"slices"
	"strings"

	"golang.org/x/tools/go/ssa"
)

// A struct can hold another struct whose methods change it, as in
//
//	func (d *Decoder) Next() (byte, error) { d.count++; return d.in.ReadByte() }
//
// The method gets a pointer into d. The copy of ReadByte gets d itself instead,
// and uses d.in wherever the original uses its receiver. Vergo then sees one
// struct that one function lends to another. A function that gets &d.in as an
// argument works in the same way.

// structPart is a pointer to a field at any depth of a struct.
type structPart struct {
	owner  capture      // a pointer to the struct
	fields []*types.Var // from the struct to the part
}

func (p *structPart) typ() types.Type { return types.NewPointer(p.fields[len(p.fields)-1].Type()) }

// fieldPath splits an expression such as d.a.b into the variable and the fields.
// It fails if a pointer other than the variable leads to the last field, or if
// that is no struct.
func fieldPath(info *types.Info, e ast.Expr) (*ast.Ident, []*types.Var) {
	switch x := ast.Unparen(e).(type) {
	case *ast.Ident:
		if v, ok := info.Uses[x].(*types.Var); ok && !v.IsField() && ownerType(v.Type()) != nil {
			return x, nil
		}
	case *ast.SelectorExpr:
		sel := info.Selections[x]
		if sel == nil || sel.Kind() != types.FieldVal {
			return nil, nil
		}
		root, fields := fieldPath(info, x.X)
		if root == nil {
			return nil, nil
		}
		if fields = appendFields(fields, info.TypeOf(x.X), sel.Index(), len(fields) == 0); fields != nil {
			return root, fields
		}
	}
	return nil, nil
}

// appendFields follows the field numbers in index from a struct of type t, or
// from a pointer to one if that is allowed.
func appendFields(fields []*types.Var, t types.Type, index []int, pointer bool) []*types.Var {
	if ptr, ok := t.Underlying().(*types.Pointer); ok && pointer {
		t = ptr.Elem()
	}
	fields = slices.Clone(fields)
	for _, i := range index {
		s, ok := t.Underlying().(*types.Struct)
		if !ok {
			return nil
		}
		fields = append(fields, s.Field(i))
		t = s.Field(i).Type()
	}
	return fields
}

// ownerType returns the declared struct type of a variable of type t, or of what
// it points to.
func ownerType(t types.Type) *types.Named {
	if ptr, ok := t.Underlying().(*types.Pointer); ok {
		t = ptr.Elem()
	}
	named, ok := types.Unalias(t).(*types.Named)
	if !ok {
		return nil
	}
	if _, ok := named.Underlying().(*types.Struct); !ok {
		return nil
	}
	return named
}

// partMethod splits the receiver of the method x, if it is a pointer to a part.
// The part of a call c.step() is c itself, so fields is then empty.
func partMethod(info *types.Info, x *ast.SelectorExpr) (*ast.Ident, []*types.Var) {
	sel := info.Selections[x]
	if sel == nil || sel.Kind() != types.MethodVal {
		return nil, nil
	}
	recv := sel.Obj().(*types.Func).Signature().Recv().Type()
	if structPointer(recv) == nil || modeledElsewhere(ownerType(recv)) {
		return nil, nil
	}
	root, fields := fieldPath(info, x.X)
	if root == nil {
		return nil, nil
	}
	embedded := sel.Index()[:len(sel.Index())-1]
	if len(embedded) != 0 {
		fields = appendFields(fields, info.TypeOf(x.X), embedded, len(fields) == 0)
	}
	if len(fields) == 0 || !types.Identical(types.NewPointer(fields[len(fields)-1].Type()), recv) {
		return root, nil
	}
	return root, fields
}

// modeledElsewhere reports whether lowering has its own model of the methods of
// t, or ignores them as it does for locks.
func modeledElsewhere(t *types.Named) bool {
	return t == nil || t.Obj().Pkg() == nil || strings.HasPrefix(t.Obj().Pkg().Path(), "sync") || t.String() == "strings.Builder"
}

// lendsPart reports whether a call passes a pointer to a part of a struct.
func lendsPart(info *types.Info, c *ast.CallExpr) bool {
	if x, ok := ast.Unparen(c.Fun).(*ast.SelectorExpr); ok {
		if _, fields := partMethod(info, x); fields != nil {
			return true
		}
	}
	return slices.ContainsFunc(c.Args, func(a ast.Expr) bool {
		a, ok := partAddress(a)
		if !ok {
			return false
		}
		_, fields := fieldPath(info, a)
		return fields != nil && ownerType(info.TypeOf(a)) != nil && !modeledElsewhere(ownerType(info.TypeOf(a)))
	})
}

// partAddress returns x for &x.
func partAddress(e ast.Expr) (ast.Expr, bool) {
	a, ok := ast.Unparen(e).(*ast.UnaryExpr)
	if !ok || a.Op != token.AND {
		return nil, false
	}
	return a.X, true
}

// part returns the pointer to these fields of root in the copy, or nil if Vergo
// does not follow it. Without fields, root has to be such a pointer already.
func (u *copyUnit) part(root *ast.Ident, fields []*types.Var) *structPart {
	if root == nil {
		return nil
	}
	v, ok := u.src.info.Uses[root].(*types.Var)
	if !ok {
		return nil
	}
	if p := u.parts[v]; p != nil {
		return &structPart{p.owner, slices.Concat(p.fields, fields)}
	}
	if len(fields) == 0 || len(u.subst) != 0 || u.known[v] != nil || u.states[v].state != nil || !u.around(v) {
		return nil
	}
	var owner capture
	switch {
	case !isPointerType(v.Type()):
		owner = u.address(root, types.NewPointer(v.Type()))
	case u.refs[v] != nil:
		return nil
	default:
		p := u.variable(v)
		owner = capture{typ: p.Type(), stable: !u.uses.shared[v], from: p, expr: func() ast.Expr { return u.c.use(p, root.Pos()) }}
	}
	return &structPart{owner, fields}
}

// passed returns the part that the argument e points to, or nil.
func (u *copyUnit) passed(e ast.Expr) *structPart {
	if id, ok := ast.Unparen(e).(*ast.Ident); ok {
		return u.part(id, nil)
	}
	x, ok := partAddress(e)
	if !ok || modeledElsewhere(ownerType(u.src.info.TypeOf(x))) || isPointerType(u.src.info.TypeOf(x)) {
		return nil
	}
	root, fields := fieldPath(u.src.info, x)
	if len(fields) == 0 {
		return nil
	}
	return u.part(root, fields)
}

// lends reports whether a call in the copy passes a part.
func (u *copyUnit) lends(v *functionValue, e *ast.CallExpr) bool {
	return v.code != nil && v.code.fn != nil && v.code.decl != nil &&
		(len(v.captures) != 0 && v.captures[0].part != nil || slices.ContainsFunc(e.Args, func(a ast.Expr) bool { return u.passed(a) != nil }))
}

// address is &owner.a.b.
func (c *copier) partPointer(p *structPart, pos token.Pos) ast.Expr {
	x, t := p.owner.expr(), p.owner.typ
	for _, f := range p.fields {
		e := &ast.SelectorExpr{X: x, Sel: c.use(f, pos)}
		c.info.Types[e] = types.TypeAndValue{Type: f.Type()}
		c.info.Selections[e] = c.chooseField(t, f)
		x, t = e, f.Type()
	}
	return c.unary(token.AND, x, p.typ(), pos)
}

type fieldChoice struct {
	from  string
	field *types.Var
}

// chooseField returns the selection of a field. Only the type checker can make
// one.
func (c *copier) chooseField(t types.Type, field *types.Var) *types.Selection {
	key := fieldChoice{c.typeKey(t), field}
	if known := c.choices[key]; known != nil {
		return known
	}
	pkg := types.NewPackage(field.Pkg().Path(), field.Pkg().Name())
	pkg.Scope().Insert(types.NewVar(token.NoPos, pkg, "owner", t))
	e := &ast.SelectorExpr{X: ast.NewIdent("owner"), Sel: ast.NewIdent(field.Name())}
	info := &types.Info{Selections: map[*ast.SelectorExpr]*types.Selection{}}
	if err := types.CheckExpr(c.fset, pkg, token.NoPos, e, info); err != nil || info.Selections[e] == nil || info.Selections[e].Obj() != field {
		panic(copyError{field.Pos(), "unsupported field " + field.Name()})
	}
	c.choices[key] = info.Selections[e]
	return info.Selections[e]
}

// partKey names the part in the key of a copy.
func (c *copier) partKey(p *structPart) string {
	key := "/part=" + c.typeKey(p.owner.typ)
	for _, f := range p.fields {
		key += "." + f.Name()
	}
	return key
}

// partSlot is the parameter of a copy that gets the owner of p instead of p.
// from is the parameter in the source, or nil if it has no name.
func (u *copyUnit) partSlot(p *structPart, from types.Object, src *packageSource, decl *ast.FuncDecl, pos token.Pos) slot {
	if from != nil {
		if uses := src.variableUses(decl); uses.assigned[from] > 1 || uses.shared[from] || uses.captured[from] {
			u.fail(pos, "a pointer to a field that the called function changes or shares")
		}
	}
	return slot{typ: p.owner.typ, expr: p.owner.expr, stable: p.owner.stable, name: "owner", set: func(n *copyUnit, v *types.Var) {
		inside := &structPart{n.captured(v), p.fields}
		if from != nil {
			n.parts[from] = inside
		}
		n.lent = append(n.lent, inside)
	}}
}

// follow returns the statement _ = &owner.a.b for each part. Go panics for a nil
// owner before the call, even if the called function does not use the part.
func (u *copyUnit) follow(pos token.Pos) []ast.Stmt {
	var out []ast.Stmt
	for _, p := range u.lent {
		out = append(out, &ast.AssignStmt{Lhs: []ast.Expr{&ast.Ident{NamePos: pos, Name: "_"}}, TokPos: pos, Tok: token.ASSIGN, Rhs: []ast.Expr{u.c.partPointer(p, pos)}})
	}
	return out
}

// partsOnly reports whether pointers to fields are the only reason to copy f.
func (g *graph) partsOnly(f *ssa.Function) bool {
	obj, ok := f.Object().(*types.Func)
	return ok && g.errors.sources != nil && g.errors.sources.reason(obj) == copyReason{parts: true}
}
