package core

import (
	"go/ast"
	"go/constant"
	"go/token"
	"go/types"
	"slices"
)

// Code that is about to append a lot can move a slice to larger memory first, as
// strconv.appendQuotedWith does:
//
//	if cap(b)-len(b) < len(s) {
//		n := make([]byte, len(b), len(b)+1+len(s)+1)
//		copy(n, b)
//		b = n
//	}
//
// The model of a slice has no capacity, so it cannot tell which way this goes.
// But b has the same elements either way. All that differs is whether b still
// shares its memory, and whether it has spare capacity. That is also what Vergo
// assumes about the result of an append: it may or may not share the memory of
// its first argument, and a second append to it may overwrite the first. So the
// copies of functions from function_copies.go have this statement instead:
//
//	b = append(b, nil...)
//
// checkOwnedSlices then rejects a program that could tell the difference, just
// as it does for any other append. A model of memory itself would take the append
// at its word, that b never moves, so elementCalls.check rejects those.
//
// Everything in the statement has to be as above, since code that Vergo leaves
// out must do nothing else. The sizes are sums of lengths and constants, which
// cannot panic. A sum too large for an int asks for more memory than there is,
// which BuiltSlicesAssumption excludes.

// reservesTexts reports whether functions of p get copies if they have such a
// statement, as strconv.Quote does.
func reservesTexts(p *types.Package) bool { return p != nil && p.Path() == "strconv" }

// reservedSlice returns the slice that s moves to larger memory, or nil if s is
// not such a statement.
func reservedSlice(info *types.Info, s ast.Stmt) *ast.Ident {
	test, ok := s.(*ast.IfStmt)
	if !ok || test.Init != nil || test.Else != nil || len(test.Body.List) != 3 {
		return nil
	}
	less, ok := ast.Unparen(test.Cond).(*ast.BinaryExpr)
	if !ok || less.Op != token.LSS || !reservedSize(info, less.Y, nil) {
		return nil
	}
	spare, ok := ast.Unparen(less.X).(*ast.BinaryExpr)
	if !ok || spare.Op != token.SUB {
		return nil
	}
	b := builtinOf(info, spare.X, "cap")
	if b == nil || info.Uses[b] != info.Uses[builtinOf(info, spare.Y, "len")] || !types.Identical(info.TypeOf(b), byteSlice) {
		return nil
	}
	slice := info.Uses[b]
	is := func(e ast.Expr, o types.Object) bool {
		id, ok := e.(*ast.Ident)
		return ok && o != nil && info.ObjectOf(id) == o
	}

	// n := make([]byte, len(b), size)
	made, ok := test.Body.List[0].(*ast.AssignStmt)
	if !ok || made.Tok != token.DEFINE || len(made.Lhs) != 1 || len(made.Rhs) != 1 {
		return nil
	}
	name, ok := made.Lhs[0].(*ast.Ident)
	if !ok || info.Defs[name] == nil {
		return nil
	}
	next := info.Defs[name]
	call, ok := made.Rhs[0].(*ast.CallExpr)
	if !ok || builtinName(info, call) != "make" || len(call.Args) != 3 || !types.Identical(next.Type(), byteSlice) {
		return nil
	}
	if length := builtinOf(info, call.Args[1], "len"); length == nil || info.Uses[length] != slice {
		return nil
	}
	if !reservedSize(info, call.Args[2], slice) {
		return nil
	}

	// copy(n, b)
	moved, ok := test.Body.List[1].(*ast.ExprStmt)
	if !ok {
		return nil
	}
	call, ok = moved.X.(*ast.CallExpr)
	if !ok || builtinName(info, call) != "copy" || len(call.Args) != 2 || !is(call.Args[0], next) || !is(call.Args[1], slice) {
		return nil
	}

	// b = n
	set, ok := test.Body.List[2].(*ast.AssignStmt)
	if !ok || set.Tok != token.ASSIGN || len(set.Lhs) != 1 || len(set.Rhs) != 1 || !is(set.Lhs[0], slice) || !is(set.Rhs[0], next) {
		return nil
	}
	return b
}

// builtinOf returns the local variable x in a call such as len(x).
func builtinOf(info *types.Info, e ast.Expr, name string) *ast.Ident {
	call, ok := ast.Unparen(e).(*ast.CallExpr)
	if !ok || builtinName(info, call) != name || len(call.Args) != 1 {
		return nil
	}
	id, ok := call.Args[0].(*ast.Ident)
	if !ok {
		return nil
	}
	v, ok := info.Uses[id].(*types.Var)
	if !ok || v.Pkg() == nil || v.Parent() == v.Pkg().Scope() {
		return nil
	}
	return id
}

// reservedSize reports whether e is a sum of lengths of slices and strings in local
// variables and of constants that are not negative. If with is set, its length
// has to be one of them, so the sum is not less than that.
func reservedSize(info *types.Info, e ast.Expr, with types.Object) bool {
	found := with == nil
	var plain func(e ast.Expr) bool
	plain = func(e ast.Expr) bool {
		e = ast.Unparen(e)
		if t := info.TypeOf(e); t == nil || !types.Identical(types.Default(t), types.Typ[types.Int]) {
			return false
		}
		if v := info.Types[e].Value; v != nil {
			return constant.Sign(v) >= 0
		}
		if sum, ok := e.(*ast.BinaryExpr); ok {
			return sum.Op == token.ADD && plain(sum.X) && plain(sum.Y)
		}
		id := builtinOf(info, e, "len")
		if id == nil {
			return false
		}
		found = found || info.Uses[id] == with
		switch t := info.TypeOf(id).Underlying().(type) {
		case *types.Slice:
			return true
		case *types.Basic:
			return t.Info()&types.IsString != 0
		}
		return false
	}
	return plain(e) && found
}

// reserved copies a statement that only moves a slice to larger memory.
func (u *copyUnit) reserved(s ast.Stmt) ast.Stmt {
	b := reservedSlice(u.src.info, s)
	if b == nil {
		return nil
	}
	v, ok := u.src.info.Uses[b].(*types.Var)
	if !ok || !u.around(v) {
		return nil
	}
	u.c.reserves = s.Pos()
	pos := s.Pos()
	none := u.c.use(types.Universe.Lookup("nil"), pos)
	u.c.info.Types[none] = u.c.template("b == nil").operand
	add := u.c.builtin("append(b, b...)", pos, u.expr(b), none)
	add.Ellipsis = pos
	return &ast.AssignStmt{Lhs: []ast.Expr{u.expr(b)}, TokPos: pos, Tok: token.ASSIGN, Rhs: []ast.Expr{add}}
}

// describesMemory reports whether p, or a function that it calls, has a model in
// which a slice is a place in memory rather than a list.
func (p *Program) describesMemory() bool {
	return p.Writable || p.HasStorage() || p.hasMemory() || slices.ContainsFunc(p.Callees, (*Program).describesMemory)
}
