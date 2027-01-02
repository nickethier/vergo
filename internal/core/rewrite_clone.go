package core

import (
	"go/ast"
	"go/token"
	"go/types"
)

// rewriteClone recognizes
//
//	s.M = maps.Clone(s.M)
//	for k, v := range s.M { s.M[k] = f(v) }
//
// No iteration can observe a previous write. Build a fresh result from
// the original entries and install it after the loop. A nil source stays
// nil and executes no writes. Copies of s still see the old map.
func (u *copyUnit) rewriteClone(list []ast.Stmt) []ast.Stmt {
	if len(list) < 2 {
		return nil
	}
	info := u.src.info
	set, ok := list[0].(*ast.AssignStmt)
	if !ok || set.Tok != token.ASSIGN || len(set.Lhs) != 1 || len(set.Rhs) != 1 {
		return nil
	}
	field, ok := ast.Unparen(set.Lhs[0]).(*ast.SelectorExpr)
	if !ok {
		return nil
	}
	call, name := libraryCall(info, set.Rhs[0])
	if name != "maps.Clone" || len(call.Args) != 1 || !samePath(info, field, call.Args[0]) {
		return nil
	}
	base, ok := ast.Unparen(field.X).(*ast.Ident)
	if !ok {
		return nil
	}
	obj, ok := info.Uses[base].(*types.Var)
	sel := info.Selections[field]
	if !ok || sel == nil || sel.Indirect() || len(sel.Index()) != 1 || !types.Identical(info.TypeOf(field), info.TypeOf(call)) {
		return nil
	}
	loop, ok := list[1].(*ast.RangeStmt)
	if !ok || loop.Tok != token.DEFINE || !samePath(info, field, loop.X) || len(loop.Body.List) != 1 {
		return nil
	}
	t := u.typ(info.TypeOf(field), field.Pos())
	m, ok := t.Underlying().(*types.Map)
	if !ok || !foundAgain(m.Key()) {
		return nil
	}
	if _, basic := m.Elem().Underlying().(*types.Basic); !basic {
		return nil
	}
	c := orderCheck{u: u, loop: loop}
	if !c.plain(obj) || defers(u.decl) {
		return nil
	}
	target, key, rhs := u.entryWrite(loop.Body.List[0], m)
	if target == nil || !samePath(info, target, field) || !c.atKey(key) || !c.total(rhs) || c.panics || !scalarOperands(info, rhs) {
		return nil
	}
	// When the only remaining operation returns another field, no one
	// can see the new entries. Keep the clone (and its reported assumption).
	if len(list) == 3 && u.node == u.decl && len(u.decl.Body.List) == 3 && returnsOtherScalar(info, list[2], field) {
		return u.stmt(set)
	}
	pos := set.Pos()
	cond := u.typed("src != nil", pos, map[string]typedPart{"src": {t, func() ast.Expr { return u.expr(field) }}})
	made := &ast.CompositeLit{Lbrace: pos, Rbrace: pos}
	u.c.info.Types[made] = types.TypeAndValue{Type: t}
	init, dst := u.newPart("updated", made, t, pos)
	stmts := []ast.Stmt{init}
	body := u.byKeys(loop, call, func() *ast.BlockStmt {
		index := &ast.IndexExpr{X: dst.make(), Lbrack: key.Pos(), Index: u.expr(key), Rbrack: key.End()}
		u.c.info.Types[index] = types.TypeAndValue{Type: m.Elem()}
		change := &ast.AssignStmt{Lhs: []ast.Expr{index}, TokPos: key.End(), Tok: token.ASSIGN, Rhs: []ast.Expr{u.expr(rhs)}}
		return &ast.BlockStmt{Lbrace: loop.Body.Lbrace, List: append(u.take(), change), Rbrace: loop.Body.Rbrace}
	})
	stmts = append(stmts, body...)
	stmts = append(stmts, &ast.AssignStmt{Lhs: []ast.Expr{u.expr(field)}, TokPos: set.TokPos, Tok: token.ASSIGN, Rhs: []ast.Expr{dst.make()}})
	return []ast.Stmt{&ast.IfStmt{If: pos, Cond: cond, Body: &ast.BlockStmt{Lbrace: pos, List: stmts, Rbrace: loop.End()}}}
}

// Restrict total expressions to scalar operations. In particular, comparing
// structs containing interface values can panic even for equal operands.
func scalarOperands(info *types.Info, e ast.Expr) bool {
	for n := range ast.Preorder(e) {
		switch n.(type) {
		case *ast.BasicLit, *ast.Ident, *ast.ParenExpr, *ast.BinaryExpr, *ast.UnaryExpr:
			if _, ok := info.TypeOf(n.(ast.Expr)).Underlying().(*types.Basic); !ok {
				return false
			}
		default:
			return false
		}
	}
	return true
}

// entryWrite accepts m[k] = v, either directly or as the entire body of
// a setter. Check the instantiated signature and the original parameter
// objects so conversions, permutations and writes to other keys stay out.
func (u *copyUnit) entryWrite(stmt ast.Stmt, m *types.Map) (target, key, value ast.Expr) {
	info := u.src.info
	var call *ast.CallExpr
	var params *types.Tuple
	if expr, ok := stmt.(*ast.ExprStmt); ok {
		call, ok = expr.X.(*ast.CallExpr)
		if !ok || len(call.Args) != 3 {
			return nil, nil, nil
		}
		f := staticFunction(info, callee(call))
		if f == nil || f.Signature().Recv() != nil || f.Signature().Variadic() || f.Signature().Results().Len() != 0 {
			return nil, nil, nil
		}
		src, decl := u.c.table.declaration(f)
		if src != u.src || decl == nil || decl.Body == nil || len(decl.Body.List) != 1 {
			return nil, nil, nil
		}
		sig := u.typ(info.TypeOf(call.Fun), call.Pos()).Underlying().(*types.Signature)
		p := sig.Params()
		if !types.Identical(p.At(0).Type().Underlying(), m) || !types.Identical(p.At(1).Type(), m.Key()) || !types.Identical(p.At(2).Type(), m.Elem()) {
			return nil, nil, nil
		}
		params = f.Signature().Params()
		stmt = decl.Body.List[0]
	}
	write, ok := stmt.(*ast.AssignStmt)
	if !ok || write.Tok != token.ASSIGN || len(write.Lhs) != 1 || len(write.Rhs) != 1 {
		return nil, nil, nil
	}
	at, ok := ast.Unparen(write.Lhs[0]).(*ast.IndexExpr)
	if !ok {
		return nil, nil, nil
	}
	if call == nil {
		return at.X, at.Index, write.Rhs[0]
	}
	for i, e := range []ast.Expr{at.X, at.Index, write.Rhs[0]} {
		id, ok := ast.Unparen(e).(*ast.Ident)
		if !ok || info.Uses[id] != params.At(i) {
			return nil, nil, nil
		}
	}
	return call.Args[0], call.Args[1], call.Args[2]
}

func returnsOtherScalar(info *types.Info, stmt ast.Stmt, field *ast.SelectorExpr) bool {
	ret, ok := stmt.(*ast.ReturnStmt)
	if !ok || len(ret.Results) != 1 {
		return false
	}
	other, ok := ast.Unparen(ret.Results[0]).(*ast.SelectorExpr)
	if !ok || !samePath(info, other.X, field.X) {
		return false
	}
	sel := info.Selections[other]
	_, scalar := info.TypeOf(other).Underlying().(*types.Basic)
	return scalar && sel != nil && sel.Kind() == types.FieldVal && len(sel.Index()) == 1 && sel.Obj() != info.Selections[field].Obj()
}
