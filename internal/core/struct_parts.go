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
// argument works in the same way. On the way there can also be an element of a
// slice, see slice_elements.go.

// structPart is a pointer to a field at any depth of a struct, or to an element
// of a slice in it.
type structPart struct {
	owner capture // a pointer to the struct
	path  []partStep
}

// partStep leads to a field of a struct or to an element of a slice.
type partStep struct {
	field *types.Var
	elem  types.Type // the type of the element, without a field
	at    ast.Expr   // the index in the source
	index capture    // the index in the copy
}

func (s partStep) typ() types.Type {
	if s.field != nil {
		return s.field.Type()
	}
	return s.elem
}

func (p *structPart) typ() types.Type { return types.NewPointer(p.path[len(p.path)-1].typ()) }

// partPath splits an expression such as d.a.b[i] into the variable and the steps
// from there. It fails if a pointer other than the variable leads to the last
// step, or if d is neither a struct nor a slice.
func partPath(info *types.Info, e ast.Expr) (*ast.Ident, []partStep) {
	switch x := ast.Unparen(e).(type) {
	case *ast.Ident:
		if v, ok := info.Uses[x].(*types.Var); ok && !v.IsField() && ownerType(v.Type()) != nil {
			return x, nil
		}
	case *ast.IndexExpr:
		return elementPath(info, x)
	case *ast.SelectorExpr:
		sel := info.Selections[x]
		if sel == nil || sel.Kind() != types.FieldVal {
			return nil, nil
		}
		root, path := partPath(info, x.X)
		if root == nil {
			return nil, nil
		}
		if path = appendFields(path, info.TypeOf(x.X), sel.Index(), len(path) == 0); path != nil {
			return root, path
		}
	}
	return nil, nil
}

// appendFields follows the field numbers in index from a struct of type t, or
// from a pointer to one if that is allowed.
func appendFields(path []partStep, t types.Type, index []int, pointer bool) []partStep {
	if ptr, ok := t.Underlying().(*types.Pointer); ok && pointer {
		t = ptr.Elem()
	}
	path = slices.Clone(path)
	for _, i := range index {
		s, ok := t.Underlying().(*types.Struct)
		if !ok {
			return nil
		}
		path = append(path, partStep{field: s.Field(i)})
		t = s.Field(i).Type()
	}
	return path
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
// The part of a call c.step() is c itself, so the path is then empty.
func partMethod(info *types.Info, x *ast.SelectorExpr) (*ast.Ident, []partStep) {
	sel := info.Selections[x]
	if sel == nil || sel.Kind() != types.MethodVal {
		return nil, nil
	}
	recv := sel.Obj().(*types.Func).Signature().Recv().Type()
	if structPointer(recv) == nil || modeledElsewhere(ownerType(recv)) {
		return nil, nil
	}
	root, path := partPath(info, x.X)
	if root == nil {
		return nil, nil
	}
	embedded := sel.Index()[:len(sel.Index())-1]
	if len(embedded) != 0 {
		path = appendFields(path, info.TypeOf(x.X), embedded, len(path) == 0)
	}
	if len(path) == 0 || !types.Identical(types.NewPointer(path[len(path)-1].typ()), recv) {
		return root, nil
	}
	return root, path
}

// modeledElsewhere reports whether lowering has its own model of the methods of
// t, or ignores them as it does for locks.
func modeledElsewhere(t *types.Named) bool {
	return t == nil || t.Obj().Pkg() == nil || strings.HasPrefix(t.Obj().Pkg().Path(), "sync") || t.String() == "strings.Builder"
}

// lendsPart reports whether a call passes a pointer to a part of a struct.
func lendsPart(info *types.Info, c *ast.CallExpr) bool {
	if x, ok := ast.Unparen(c.Fun).(*ast.SelectorExpr); ok {
		if _, path := partMethod(info, x); path != nil {
			return true
		}
	}
	return slices.ContainsFunc(c.Args, func(a ast.Expr) bool {
		a, ok := partAddress(a)
		if !ok {
			return false
		}
		_, path := partPath(info, a)
		return path != nil && ownerType(info.TypeOf(a)) != nil && !modeledElsewhere(ownerType(info.TypeOf(a)))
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

// part returns the pointer to the end of a path from root in the copy, or nil if
// Vergo does not follow it. Without a path, root has to be such a pointer already.
func (u *copyUnit) part(root *ast.Ident, path []partStep) *structPart {
	if root == nil {
		return nil
	}
	v, ok := u.src.info.Uses[root].(*types.Var)
	if !ok || !u.followsIndexes(path) {
		return nil
	}
	if p := u.parts[v]; p != nil {
		return u.oneElement(root, &structPart{p.owner, slices.Concat(p.path, u.indexed(path))})
	}
	if len(path) == 0 || len(u.subst) != 0 || u.known[v] != nil || !u.around(v) {
		return nil
	}
	if ref := u.states[v]; ref.state != nil {
		if path[0].field != nil || u.unfollowed {
			return nil
		}
		first := partStep{field: ref.state.fields[v]}
		return u.oneElement(root, &structPart{u.stateAddress(ref, root.Pos()), slices.Concat([]partStep{first}, u.indexed(path))})
	}
	var owner capture
	switch {
	case path[0].field == nil:
		return nil // share did not move the slice to a struct.
	case !isPointerType(v.Type()):
		owner = u.address(root, types.NewPointer(v.Type()))
	case u.refs[v] != nil:
		return nil
	case u.pointees[v] != nil:
		owner = u.addressOf(u.pointees[v], root.Pos())
	default:
		p := u.variable(v)
		owner = capture{typ: p.Type(), stable: !u.uses.shared[v], from: p, expr: func() ast.Expr { return u.c.use(p, root.Pos()) }}
	}
	return u.oneElement(root, &structPart{owner, u.indexed(path)})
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
	root, path := partPath(u.src.info, x)
	if len(path) == 0 {
		return nil
	}
	return u.part(root, path)
}

// lends reports whether a call in the copy passes a part.
func (u *copyUnit) lends(v *functionValue, e *ast.CallExpr) bool {
	return v.code != nil && v.code.fn != nil && v.code.decl != nil &&
		(len(v.captures) != 0 && v.captures[0].part != nil || slices.ContainsFunc(e.Args, func(a ast.Expr) bool { return u.passed(a) != nil }))
}

// partPointer is &owner.a.b, or &owner.a[i] for an element.
func (c *copier) partPointer(p *structPart, pos token.Pos) ast.Expr {
	x, t := p.owner.expr(), p.owner.typ
	for _, s := range p.path {
		if s.field == nil {
			x = &ast.IndexExpr{X: x, Lbrack: pos, Index: s.index.expr(), Rbrack: pos}
		} else {
			e := &ast.SelectorExpr{X: x, Sel: c.use(s.field, pos)}
			c.info.Selections[e] = c.chooseField(t, s.field)
			x = e
		}
		t = s.typ()
		tv := c.addressable()
		tv.Type = t
		c.info.Types[x] = tv
	}
	return c.unary(token.AND, x, p.typ(), pos)
}

// addressable is what the type checker says about a variable or a part of one.
// The SSA builder then loads only that part.
func (c *copier) addressable() types.TypeAndValue {
	if c.variable.Type == nil {
		pkg := types.NewPackage("copy", "copy")
		pkg.Scope().Insert(types.NewVar(token.NoPos, pkg, "x", types.Typ[types.Int]))
		e := ast.NewIdent("x")
		info := &types.Info{Types: map[ast.Expr]types.TypeAndValue{}}
		if err := types.CheckExpr(c.fset, pkg, token.NoPos, e, info); err != nil {
			panic(err)
		}
		c.variable = info.Types[e]
	}
	return c.variable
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
		panic(copyError{pos: field.Pos(), msg: "unsupported field " + field.Name()})
	}
	c.choices[key] = info.Selections[e]
	return info.Selections[e]
}

// partKey names the part in the key of a copy.
func (c *copier) partKey(p *structPart) string {
	key := "/part=" + c.typeKey(p.owner.typ)
	for _, s := range p.path {
		if s.field != nil {
			key += "." + s.field.Name()
		} else {
			key += "[" + c.typeKey(s.index.typ) + "]"
		}
	}
	return key
}

// partSlots are the parameters of a copy that gets the owner of p instead of p,
// and the index of an element. from is the parameter in the source, or nil if it
// has no name.
func (u *copyUnit) partSlots(p *structPart, from types.Object, src *packageSource, decl *ast.FuncDecl, pos token.Pos) []slot {
	if from != nil {
		if uses := src.variableUses(decl); uses.assigned[from] > 1 || uses.shared[from] || uses.captured[from] {
			u.fail(pos, "a pointer to a field that the called function changes or shares")
		}
	}
	inside := &structPart{path: slices.Clone(p.path)}
	out := []slot{{typ: p.owner.typ, expr: p.owner.expr, stable: p.owner.stable, name: "owner", set: func(n *copyUnit, v *types.Var) {
		inside.owner = n.captured(v)
		if from != nil {
			n.parts[from] = inside
		}
		n.lent = append(n.lent, inside)
	}}}
	for i, s := range p.path {
		if s.field == nil {
			if !u.c.element.IsValid() {
				u.c.element = pos
			}
			out = append(out, slot{typ: s.index.typ, expr: s.index.expr, name: "at", set: func(n *copyUnit, v *types.Var) {
				inside.path[i].index = n.captured(v)
			}})
		}
	}
	return out
}

// follow returns the statement _ = &owner.a.b for each part. Go panics for a nil
// owner, or an index out of range, before the call, even if the called function does not use the part.
func (u *copyUnit) follow(pos token.Pos) []ast.Stmt {
	var out []ast.Stmt
	for _, p := range u.lent {
		out = append(out, &ast.AssignStmt{Lhs: []ast.Expr{&ast.Ident{NamePos: pos, Name: "_"}}, TokPos: pos, Tok: token.ASSIGN, Rhs: []ast.Expr{u.c.partPointer(p, pos)}})
	}
	return out
}

// followsFunctions reports whether function values are a reason to copy f.
func (g *graph) followsFunctions(f *ssa.Function) bool {
	obj, ok := f.Object().(*types.Func)
	return ok && g.errors.sources != nil && g.errors.sources.reason(obj).functions
}
