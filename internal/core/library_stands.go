package core

import (
	"go/ast"
	"go/token"
	"go/types"
)

// copiesList writes the two statements
//
//	ys := make([]T, len(xs))
//	copy(ys, xs)
//
// as ys := append([]T{}, xs...), which has the same elements and is not nil
// either. No code runs between the two, so xs is the same slice in both.
func (u *copyUnit) copiesList(list []ast.Stmt) ast.Stmt {
	info := u.src.info
	if len(list) < 2 {
		return nil
	}
	set, ok := list[0].(*ast.AssignStmt)
	if !ok || len(set.Lhs) != 1 || len(set.Rhs) != 1 || set.Tok != token.DEFINE && set.Tok != token.ASSIGN {
		return nil
	}
	id, named := set.Lhs[0].(*ast.Ident)
	made, called := ast.Unparen(set.Rhs[0]).(*ast.CallExpr)
	next, plain := list[1].(*ast.ExprStmt)
	if !named || !called || !plain || builtinName(info, made) != "make" || len(made.Args) < 2 {
		return nil
	}
	c, ok := ast.Unparen(next.X).(*ast.CallExpr)
	if !ok || builtinName(info, c) != "copy" {
		return nil
	}
	o, ok := info.ObjectOf(id).(*types.Var)
	to, isName := ast.Unparen(c.Args[0]).(*ast.Ident)
	from := c.Args[1]
	if !ok || !isName || info.Uses[to] != o || !u.around(o) || !isPath(info, from) || usesVariable(info, from, o) ||
		!types.Identical(o.Type(), info.TypeOf(from)) || !types.Identical(o.Type(), info.TypeOf(made)) {
		return nil
	}
	for _, size := range made.Args[1:] {
		size, ok := ast.Unparen(size).(*ast.CallExpr)
		if !ok || builtinName(info, size) != "len" || !samePath(info, size.Args[0], from) {
			return nil
		}
	}
	t := u.typ(o.Type(), made.Pos())
	empty := &ast.CompositeLit{Lbrace: made.Pos(), Rbrace: made.Pos()}
	u.c.info.Types[empty] = types.TypeAndValue{Type: t}
	own := u.c.builtin("append(r, r...)", c.Pos(), empty, u.expr(from))
	own.Ellipsis = c.Pos()
	u.c.info.Types[own] = types.TypeAndValue{Type: t}
	fun := u.c.info.Types[own.Fun]
	fun.Type = types.NewSignatureType(nil, nil, nil, types.NewTuple(types.NewParam(0, nil, "", t), types.NewParam(0, nil, "", t)), types.NewTuple(types.NewParam(0, nil, "", t)), true)
	u.c.info.Types[own.Fun] = fun
	return u.setNew(id, set, own)
}

// setNew is the statement from with the value to for the variable that id names.
// The variable can be a field here, see shared_state.go, which cannot stand on
// the left of :=.
func (u *copyUnit) setNew(id *ast.Ident, from *ast.AssignStmt, to ast.Expr) ast.Stmt {
	if o := u.src.info.ObjectOf(id); u.states[o].state != nil {
		return u.store(o, to, from.TokPos)
	}
	return &ast.AssignStmt{Lhs: []ast.Expr{u.expr(id)}, TokPos: from.TokPos, Tok: from.Tok, Rhs: []ast.Expr{to}}
}

// characterTables are the lists of tables in package unicode, which the package
// itself never changes, with the names of the tables.
var characterTables = map[string][]string{
	"PrintRanges":   {"L", "M", "N", "P", "S"},
	"GraphicRanges": {"L", "M", "N", "P", "S", "Zs"},
}

// inTables writes unicode.In(r, A, B) as unicode.Is(A, r) || unicode.Is(B, r),
// or returns nil.
func (u *copyUnit) inTables(x *ast.CallExpr) ast.Expr {
	info := u.src.info
	f := staticFunction(info, callee(x))
	if f == nil || f.FullName() != "unicode.In" || len(x.Args) < 2 {
		return nil
	}
	if !isPath(info, x.Args[0]) && info.Types[x.Args[0]].Value == nil {
		return nil // Go evaluates it once.
	}
	var tables []func() ast.Expr
	if x.Ellipsis.IsValid() {
		list := libraryVariable(info, x.Args[1])
		if list == nil || list.Pkg() != f.Pkg() || characterTables[list.Name()] == nil || u.c.changes(list) != "" {
			return nil
		}
		for _, name := range characterTables[list.Name()] {
			tables = append(tables, func() ast.Expr {
				table := f.Pkg().Scope().Lookup(name)
				id := u.c.use(table, x.Pos())
				u.c.info.Types[id] = types.TypeAndValue{Type: table.Type()}
				return id
			})
		}
		u.c.reads = append(u.c.reads, "unicode."+list.Name())
	} else {
		for _, table := range x.Args[1:] {
			if libraryVariable(info, table) == nil {
				return nil
			}
			tables = append(tables, func() ast.Expr { return u.expr(table) })
		}
	}
	is := f.Pkg().Scope().Lookup("Is").(*types.Func)
	yes := types.TypeAndValue{Type: types.Typ[types.Bool]}
	var out ast.Expr
	for _, table := range tables {
		id := u.c.use(is, x.Pos())
		u.c.info.Types[id] = types.TypeAndValue{Type: is.Type()}
		call := &ast.CallExpr{Fun: id, Lparen: x.Lparen, Args: []ast.Expr{table(), u.expr(x.Args[0])}, Rparen: x.Rparen}
		u.c.info.Types[call] = yes
		if out == nil {
			out = call
			continue
		}
		out = &ast.BinaryExpr{X: out, OpPos: x.Pos(), Op: token.LOR, Y: call}
		u.c.info.Types[out] = yes
	}
	return out
}

// libraryVariable returns the package variable that e names, or nil.
func libraryVariable(info *types.Info, e ast.Expr) *types.Var {
	id, ok := ast.Unparen(e).(*ast.Ident)
	if s, selects := ast.Unparen(e).(*ast.SelectorExpr); selects {
		id, ok = s.Sel, true
	}
	if !ok {
		return nil
	}
	v, ok := info.Uses[id].(*types.Var)
	if !ok || v.Pkg() == nil || v.Parent() != v.Pkg().Scope() {
		return nil
	}
	return v
}

// libraryCopy reports whether calls of f, a function of Go's library, become
// calls of a copy. These pass a function literal on, or tables of characters.
func libraryCopy(f *types.Func) bool {
	switch f.FullName() {
	case "sort.SearchInts", "sort.SearchFloat64s", "sort.SearchStrings", "unicode.In", "unicode.IsPrint", "unicode.IsGraphic":
		return true
	}
	return false
}
