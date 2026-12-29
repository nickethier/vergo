package core

import (
	"go/ast"
	"go/token"
	"go/types"
)

// A function literal often fills a struct around it, as in
//
//	var sum Summary
//	err := db.Orders(ctx, func(o Order) bool { sum.Count++; return true })
//
// Where the literals of a function share its variables, see allHanded, the copy
// has one variable for each field of such a struct. The struct itself exists
// only where the source reads all of it.

const maxSplitFields = 24

// findSplits finds the structs to split. None is declared in a loop, so each
// has one set of variables.
func (u *copyUnit) findSplits() {
	u.splits = map[types.Object][]*types.Var{}
	if !u.direct || !u.c.shares || u.node != u.decl {
		return
	}
	info := u.src.info
	refused := map[types.Object]bool{}
	named := func(e ast.Expr) types.Object {
		if id, ok := ast.Unparen(e).(*ast.Ident); ok {
			return info.Uses[id]
		}
		return nil
	}
	refuse := func(n ast.Node) {
		ast.Inspect(n, func(n ast.Node) bool {
			if id, ok := n.(*ast.Ident); ok {
				refused[info.ObjectOf(id)] = true
			}
			return true
		})
	}
	var found []*types.Var
	loops := 0
	var visit func(n ast.Node) bool
	declare := func(id *ast.Ident) {
		if o, ok := info.Defs[id].(*types.Var); ok && loops == 0 && u.uses.captured[o] && u.splittable(o.Type(), o.Pkg()) {
			found = append(found, o)
		}
	}
	visit = func(n ast.Node) bool {
		switch x := n.(type) {
		case *ast.ForStmt, *ast.RangeStmt:
			if r, ok := n.(*ast.RangeStmt); ok {
				for _, e := range []ast.Expr{r.Key, r.Value} {
					if e != nil {
						refuse(e)
					}
				}
			}
			loops++
			ast.Inspect(n, func(m ast.Node) bool { return m == n || visit(m) })
			loops--
			return false
		case *ast.UnaryExpr:
			if x.Op == token.AND {
				refuse(x.X)
			}
		case *ast.SliceExpr:
			if _, slice := info.TypeOf(x.X).Underlying().(*types.Slice); !slice {
				refuse(x.X)
			}
		case *ast.SelectorExpr:
			o := named(x.X)
			if sel := info.Selections[x]; o != nil && sel != nil && (sel.Kind() != types.FieldVal || len(sel.Index()) != 1) {
				refused[o] = true
			} else if sel != nil && sel.Kind() == types.MethodVal && isPointerType(sel.Obj().(*types.Func).Signature().Recv().Type()) {
				refuse(x.X)
			}
		case *ast.DeclStmt:
			for _, spec := range x.Decl.(*ast.GenDecl).Specs {
				if v, ok := spec.(*ast.ValueSpec); ok && len(v.Names) == 1 && len(x.Decl.(*ast.GenDecl).Specs) == 1 {
					declare(v.Names[0])
				}
			}
		case *ast.AssignStmt:
			for _, e := range x.Lhs {
				id, ok := ast.Unparen(e).(*ast.Ident)
				if !ok {
					continue
				}
				if len(x.Lhs) != 1 {
					refused[info.ObjectOf(id)] = true
				} else if x.Tok == token.DEFINE {
					declare(id)
				}
			}
		}
		return true
	}
	ast.Inspect(u.decl.Body, visit)
	for _, o := range found {
		if refused[o] {
			continue
		}
		s := u.typ(o.Type(), o.Pos()).Underlying().(*types.Struct)
		for f := range s.Fields() {
			v := types.NewVar(o.Pos(), u.pkg.pkg, o.Name()+"_"+f.Name(), f.Type())
			u.owned[v] = true
			u.splits[o] = append(u.splits[o], v)
		}
	}
}

func (u *copyUnit) splittable(t types.Type, p *types.Package) bool {
	if n, named := types.Unalias(t).(*types.Named); len(u.subst) != 0 || named && n.Obj().Pkg() != p {
		return false
	}
	s, ok := t.Underlying().(*types.Struct)
	if !ok || s.NumFields() == 0 || s.NumFields() > maxSplitFields || isTime(t) || isFunctionStruct(t) {
		return false
	}
	for f := range s.Fields() {
		if _, inner := f.Type().Underlying().(*types.Struct); inner && !isTime(f.Type()) && !u.splittable(f.Type(), p) {
			return false
		}
		if f.Embedded() || f.Name() == "_" {
			return false
		}
	}
	return true
}

// splitStmt copies a statement that declares such a struct or sets all of it.
func (u *copyUnit) splitStmt(s ast.Stmt) ([]ast.Stmt, bool) {
	if len(u.splits) == 0 {
		return nil, false
	}
	info := u.src.info
	var o types.Object
	var value ast.Expr
	declares := true
	switch x := s.(type) {
	case *ast.DeclStmt:
		if d := x.Decl.(*ast.GenDecl); d.Tok == token.VAR && len(d.Specs) == 1 {
			v := d.Specs[0].(*ast.ValueSpec)
			o = info.Defs[v.Names[0]]
			if len(v.Values) == 1 {
				value = v.Values[0]
			}
		}
	case *ast.AssignStmt:
		if id, ok := ast.Unparen(x.Lhs[0]).(*ast.Ident); ok && len(x.Lhs) == 1 {
			o, value, declares = info.ObjectOf(id), x.Rhs[0], x.Tok == token.DEFINE
		}
	}
	vars := u.splits[o]
	if o == nil || vars == nil {
		return nil, false
	}
	var out []ast.Stmt
	if value == nil {
		for _, v := range vars {
			spec := &ast.ValueSpec{Names: []*ast.Ident{u.c.definition(v)}, Type: &ast.Ident{NamePos: s.Pos(), Name: "_"}}
			out = append(out, &ast.DeclStmt{Decl: &ast.GenDecl{TokPos: s.Pos(), Tok: token.VAR, Specs: []ast.Spec{spec}}})
		}
		return out, true
	}
	set := &ast.AssignStmt{TokPos: s.Pos(), Tok: token.ASSIGN}
	if declares {
		set.Tok = token.DEFINE
	}
	fields := u.fieldValues(value)
	if fields == nil {
		whole := types.NewVar(s.Pos(), u.pkg.pkg, o.Name(), o.Type())
		u.owned[whole] = true
		out = append(out, &ast.AssignStmt{Lhs: []ast.Expr{u.c.definition(whole)}, TokPos: s.Pos(), Tok: token.DEFINE, Rhs: []ast.Expr{u.expr(value)}})
		for f := range o.Type().Underlying().(*types.Struct).Fields() {
			e := &ast.SelectorExpr{X: u.c.use(whole, s.Pos()), Sel: u.c.use(f, s.Pos())}
			tv := u.c.addressable()
			tv.Type = f.Type()
			u.c.info.Types[e] = tv
			u.c.info.Selections[e] = u.c.chooseField(o.Type(), f)
			fields = append(fields, e)
		}
	}
	for _, v := range vars {
		if declares {
			set.Lhs = append(set.Lhs, u.c.definition(v))
		} else {
			set.Lhs = append(set.Lhs, u.c.use(v, s.Pos()))
		}
	}
	set.Rhs = fields
	return append(out, set), true
}

// fieldValues returns the fields of a composite literal, or nil if e is none or
// evaluates them in another order.
func (u *copyUnit) fieldValues(e ast.Expr) []ast.Expr {
	x, ok := ast.Unparen(e).(*ast.CompositeLit)
	if !ok {
		return nil
	}
	s, ok := u.src.info.TypeOf(x).Underlying().(*types.Struct)
	if !ok {
		return nil
	}
	values := map[string]ast.Expr{}
	next := 0
	for i, e := range x.Elts {
		name := s.Field(i).Name()
		if pair, ok := e.(*ast.KeyValueExpr); ok {
			name, e = pair.Key.(*ast.Ident).Name, pair.Value
		}
		for s.Field(next).Name() != name {
			if next++; next == s.NumFields() {
				return nil
			}
		}
		values[name] = e
	}
	out := []ast.Expr{}
	for f := range s.Fields() {
		if e := values[f.Name()]; e != nil {
			out = append(out, u.expr(e))
		} else {
			out = append(out, u.c.zero(f.Type(), x.Pos()).expr())
		}
	}
	return out
}

// splitField copies x.f for such a struct x.
func (u *copyUnit) splitField(x *ast.SelectorExpr) ast.Expr {
	id, ok := ast.Unparen(x.X).(*ast.Ident)
	if !ok || u.splits[u.src.info.Uses[id]] == nil {
		return nil
	}
	return u.c.use(u.splits[u.src.info.Uses[id]][u.src.info.Selections[x].Index()[0]], x.Pos())
}

// splitWhole returns a struct with what the variables for o have.
func (u *copyUnit) splitWhole(o types.Object, pos token.Pos) ast.Expr {
	out := &ast.CompositeLit{Lbrace: pos, Rbrace: pos}
	for _, v := range u.splits[o] {
		out.Elts = append(out.Elts, u.c.use(v, pos))
	}
	u.c.info.Types[out] = types.TypeAndValue{Type: o.Type()}
	return out
}
