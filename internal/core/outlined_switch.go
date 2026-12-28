package core

import (
	"go/ast"
	"go/constant"
	"go/token"
	"go/types"
	"slices"
)

// strings.Repeat first compares its text with a few constants, in a switch inside
// another one. A model repeats the rest of the function after each way through
// such a switch, which is far too much. The copy has the switch in a function of
// its own:
//
//	switch s[0] {            if r, ok := Repeat_switch(s, n); ok {
//	case ' ': return a[:n]       return r
//	}                        }
//
// Repeat_switch returns a[:n], true where the original returns a[:n], and
// "", false where it goes on.

// outlined is the original variables that the switch reads. It returns nil if the
// switch does more than read variables and return.
func (u *copyUnit) outlined(x *ast.SwitchStmt) []*types.Var {
	results := u.decl.Type.Results
	if u.inside != nil || !inStrings(u.src.packageOf(u.decl)) || u.node != u.decl || results.NumFields() != 1 || len(results.List[0].Names) != 0 ||
		!types.Identical(u.src.info.TypeOf(results.List[0].Type), types.Typ[types.String]) || x.Init != nil {
		return nil
	}
	nested := u.returns
	plain := true
	ast.Inspect(x.Body, func(n ast.Node) bool {
		switch n := n.(type) {
		case *ast.SwitchStmt:
			nested = true
			plain = plain && n.Init == nil
		case nil, *ast.BlockStmt, *ast.CaseClause, *ast.ReturnStmt, ast.Expr:
			_, lit := n.(*ast.FuncLit)
			plain = plain && !lit
		default:
			plain = false
		}
		return plain
	})
	if !nested || !plain {
		return nil
	}
	var out []*types.Var
	ast.Inspect(x, func(n ast.Node) bool {
		if id, ok := n.(*ast.Ident); ok {
			if v, ok := u.src.info.Uses[id].(*types.Var); ok && u.around(v) && !slices.Contains(out, v) {
				out = append(out, v)
			}
		}
		return true
	})
	if slices.ContainsFunc(out, func(v *types.Var) bool {
		return u.texts[v] != nil || u.known[v] != nil || u.refs[v] != nil || u.states[v].state != nil
	}) {
		return nil
	}
	return out
}

func (src *packageSource) packageOf(decl *ast.FuncDecl) *types.Package {
	return src.info.Defs[decl.Name].Pkg()
}

// outline copies the switch into a function of its own and returns the call.
func (u *copyUnit) outline(x *ast.SwitchStmt, reads []*types.Var) ast.Stmt {
	pos, c := x.Pos(), u.c
	n := &copyUnit{c: c, src: u.src, decl: u.decl, node: u.node, pkg: u.pkg, name: u.pkg.unique(u.name + "_switch"), returns: true}
	n.start()
	params, args := &ast.FieldList{Opening: pos, Closing: pos}, []ast.Expr{}
	var vars []*types.Var
	field := func(names ...*ast.Ident) *ast.Field {
		return &ast.Field{Names: names, Type: &ast.Ident{NamePos: pos, Name: "_"}}
	}
	for _, v := range reads {
		p := types.NewParam(pos, u.pkg.pkg, v.Name(), v.Type())
		n.define(v, p)
		vars = append(vars, p)
		params.List = append(params.List, field(c.definition(p)))
		args = append(args, c.use(u.variable(v), pos))
	}
	text, yes := types.Typ[types.String], types.Typ[types.Bool]
	results := types.NewTuple(types.NewVar(pos, u.pkg.pkg, "", text), types.NewVar(pos, u.pkg.pkg, "", yes))
	fn := types.NewFunc(pos, u.pkg.pkg, n.name, types.NewSignatureType(nil, nil, nil, types.NewTuple(vars...), results, false))
	body := &ast.BlockStmt{Lbrace: pos, Rbrace: x.End(), List: []ast.Stmt{
		n.generic(x).(ast.Stmt),
		&ast.ReturnStmt{Return: x.End(), Results: []ast.Expr{c.constant(constant.MakeString(""), text, pos), c.constant(constant.MakeBool(false), yes, pos)}},
	}}
	c.add(u.pkg, u.src, u.decl, &ast.FuncDecl{
		Name: c.definition(fn), Type: &ast.FuncType{Func: pos, Params: params, Results: &ast.FieldList{List: []*ast.Field{field(), field()}}}, Body: body,
	})
	result, ok := types.NewVar(pos, u.pkg.pkg, "result", text), types.NewVar(pos, u.pkg.pkg, "ok", yes)
	call := &ast.CallExpr{Fun: c.use(fn, pos), Lparen: pos, Args: args, Rparen: pos}
	c.info.Types[call] = types.TypeAndValue{Type: results}
	leave := &ast.ReturnStmt{Return: pos, Results: []ast.Expr{c.use(result, pos)}}
	if u.returns {
		leave.Results = append(leave.Results, c.constant(constant.MakeBool(true), yes, pos))
	}
	return &ast.IfStmt{
		If:   pos,
		Init: &ast.AssignStmt{Lhs: []ast.Expr{c.definition(result), c.definition(ok)}, TokPos: pos, Tok: token.DEFINE, Rhs: []ast.Expr{call}},
		Cond: c.use(ok, pos),
		Body: &ast.BlockStmt{Lbrace: pos, List: []ast.Stmt{leave}, Rbrace: x.End()},
	}
}

// returned copies a return statement of an outlined switch.
func (u *copyUnit) returned(x *ast.ReturnStmt) ast.Stmt {
	return &ast.ReturnStmt{Return: x.Return, Results: []ast.Expr{
		u.expr(x.Results[0]), u.c.constant(constant.MakeBool(true), types.Typ[types.Bool], x.Pos()),
	}}
}
