package core

import (
	"go/ast"
	"go/token"
	"go/types"
	"slices"
)

// copiesList writes statements that make a slice and fill all of it with copies,
// such as
//
//	ys := make([]byte, len(a)+len(b))
//	copy(ys[copy(ys, a):], b)
//
// as ys := append(append([]byte{}, a...), b...), which has the same elements and
// is not nil either. A part can be a string. No other code runs between the
// statements, so a and b are the same in all of them. It returns how many
// statements there are, or 0.
func (u *copyUnit) copiesList(list []ast.Stmt) ([]ast.Stmt, int) {
	info := u.src.info
	if len(list) < 2 {
		return nil, 0
	}
	set, ok := list[0].(*ast.AssignStmt)
	if !ok || len(set.Lhs) != 1 || len(set.Rhs) != 1 || set.Tok != token.DEFINE && set.Tok != token.ASSIGN {
		return nil, 0
	}
	id, named := set.Lhs[0].(*ast.Ident)
	made, called := ast.Unparen(set.Rhs[0]).(*ast.CallExpr)
	if !named || !called || builtinName(info, made) != "make" || len(made.Args) < 2 {
		return nil, 0
	}
	o, ok := info.ObjectOf(id).(*types.Var)
	if !ok || !u.around(o) || !types.Identical(o.Type(), info.TypeOf(made)) {
		return nil, 0
	}
	f := &filledList{info: info, list: o}
	if f.parts, ok = lengthSum(info, made.Args[1]); !ok || !slices.ContainsFunc(list[1:min(len(list), 3)], f.starts) {
		return nil, 0
	}
	if len(made.Args) == 3 {
		if capacity, ok := lengthSum(info, made.Args[2]); !ok || !slices.EqualFunc(f.parts, capacity, func(a, b ast.Expr) bool { return samePath(info, a, b) }) {
			return nil, 0
		}
	}
	for _, part := range f.parts {
		if usesVariable(info, part, o) || !copyFills(o.Type(), info.TypeOf(part)) {
			return nil, 0
		}
	}
	used := 1
	for _, s := range list[1:] {
		if f.done == len(f.parts) || !f.fills(s) {
			break
		}
		used++
	}
	if f.done != len(f.parts) {
		return nil, 0
	}
	t := u.typ(o.Type(), made.Pos())
	var own ast.Expr = &ast.CompositeLit{Lbrace: made.Pos(), Rbrace: made.Pos()}
	u.c.info.Types[own] = types.TypeAndValue{Type: t}
	parts := make([]ast.Expr, len(f.parts))
	for i, part := range f.parts {
		parts[i] = u.expr(part)
	}
	if len(parts) > 1 && types.Identical(o.Type().Underlying(), byteSlice) {
		parts = []ast.Expr{u.joinedText(f, parts)}
	}
	for _, part := range parts {
		all := u.c.builtin("append(r, r...)", part.Pos(), own, part)
		all.Ellipsis = part.Pos()
		u.c.info.Types[all] = types.TypeAndValue{Type: t}
		fun := u.c.info.Types[all.Fun]
		from := types.Default(u.c.info.TypeOf(part))
		fun.Type = types.NewSignatureType(nil, nil, nil, types.NewTuple(types.NewParam(0, nil, "", t), types.NewParam(0, nil, "", from)), types.NewTuple(types.NewParam(0, nil, "", t)), true)
		u.c.info.Types[all.Fun] = fun
		own = all
	}
	out := []ast.Stmt{u.setNew(id, set, own)}
	if f.count != nil {
		out = append(out, u.countedParts(f))
	}
	return out, used
}

// joinedText writes the parts of a list of bytes as one string, as in
// string(a) + b. Two calls of append would have to share memory.
func (u *copyUnit) joinedText(f *filledList, parts []ast.Expr) ast.Expr {
	text := types.TypeAndValue{Type: types.Typ[types.String]}
	var sum ast.Expr
	for i, part := range parts {
		if t := f.info.TypeOf(f.parts[i]); !types.Identical(t, text.Type) {
			part = u.c.builtin("string(b)", part.Pos(), part)
		}
		if sum == nil {
			sum = part
			continue
		}
		sum = &ast.BinaryExpr{X: sum, OpPos: part.Pos(), Op: token.ADD, Y: part}
		u.c.info.Types[sum] = text
	}
	return sum
}

// copyFills reports whether copy can fill a slice of type list from a value of
// type part, and append gives the same.
func copyFills(list, part types.Type) bool {
	return types.Identical(list, part) || types.Identical(list.Underlying(), byteSlice) && types.Identical(part.Underlying(), types.Typ[types.String])
}

// lengthSum returns the operands of a sum such as len(a) + len(b).
func lengthSum(info *types.Info, e ast.Expr) ([]ast.Expr, bool) {
	switch x := ast.Unparen(e).(type) {
	case *ast.BinaryExpr:
		a, ok := lengthSum(info, x.X)
		b, both := lengthSum(info, x.Y)
		return append(a, b...), ok && both && x.Op == token.ADD
	case *ast.CallExpr:
		return x.Args, builtinName(info, x) == "len" && isPath(info, x.Args[0])
	}
	return nil, false
}

// filledList is a new slice that copies fill from its start on.
type filledList struct {
	info  *types.Info
	list  *types.Var
	parts []ast.Expr
	done  int // how many parts are in the list

	count   *ast.Ident // a variable with the length of the first counted parts, or nil
	counted int
}

// starts reports whether s can be the first copy into the list.
func (f *filledList) starts(s ast.Stmt) bool {
	try := *f
	return try.fills(s)
}

// fills reports whether s copies the next parts, and counts them.
func (f *filledList) fills(s ast.Stmt) bool {
	switch s := s.(type) {
	case *ast.ExprStmt:
		return f.copies(s.X)
	case *ast.AssignStmt:
		if len(s.Lhs) != 1 || len(s.Rhs) != 1 {
			return false
		}
		id, ok := s.Lhs[0].(*ast.Ident)
		before := f.done
		switch {
		case !ok || id.Name == "_":
			return false
		case s.Tok == token.DEFINE && f.count == nil && f.done == 0:
			// n := copy(ys, a)
			if !f.copies(s.Rhs[0]) || f.done != 1 {
				return false
			}
			f.count, f.counted = id, 1
			return true
		case s.Tok == token.ADD_ASSIGN && f.count != nil && f.counted == f.done && f.info.Uses[id] == f.info.Defs[f.count]:
			// n += copy(ys[n:], b)
			if !f.copies(s.Rhs[0]) || f.done != before+1 {
				return false
			}
			f.counted++
			return true
		}
	}
	return false
}

// copies reports whether e is a call of copy that adds the next part.
func (f *filledList) copies(e ast.Expr) bool {
	c, ok := ast.Unparen(e).(*ast.CallExpr)
	if !ok || builtinName(f.info, c) != "copy" {
		return false
	}
	to := ast.Unparen(c.Args[0])
	if at, ok := to.(*ast.SliceExpr); ok {
		if at.Low == nil || at.High != nil || at.Max != nil || !f.end(at.Low) {
			return false
		}
		to = ast.Unparen(at.X)
	} else if f.done != 0 {
		return false
	}
	id, ok := to.(*ast.Ident)
	if !ok || f.info.Uses[id] != f.list || f.done == len(f.parts) || !samePath(f.info, c.Args[1], f.parts[f.done]) {
		return false
	}
	f.done++
	return true
}

// end reports whether e is the length of the parts that are in the list. It can
// copy the first one.
func (f *filledList) end(e ast.Expr) bool {
	if id, ok := ast.Unparen(e).(*ast.Ident); ok && f.count != nil {
		return f.info.Uses[id] == f.info.Defs[f.count] && f.counted == f.done
	}
	if f.done == 0 {
		return f.copies(e) && f.done == 1
	}
	parts, ok := lengthSum(f.info, e)
	return ok && slices.EqualFunc(parts, f.parts[:f.done], func(a, b ast.Expr) bool { return samePath(f.info, a, b) })
}

// countedParts defines the variable that counted the elements.
func (u *copyUnit) countedParts(f *filledList) ast.Stmt {
	var sum ast.Expr
	number := types.TypeAndValue{Type: types.Typ[types.Int]}
	for _, part := range f.parts[:f.counted] {
		size := u.c.builtin("len(s)", part.Pos(), u.expr(part))
		fun := u.c.info.Types[size.Fun]
		fun.Type = types.NewSignatureType(nil, nil, nil, types.NewTuple(types.NewParam(0, nil, "", types.Default(u.typ(f.info.TypeOf(part), part.Pos())))), types.NewTuple(types.NewParam(0, nil, "", number.Type)), false)
		u.c.info.Types[size.Fun] = fun
		if sum == nil {
			sum = size
			continue
		}
		sum = &ast.BinaryExpr{X: sum, OpPos: part.Pos(), Op: token.ADD, Y: size}
		u.c.info.Types[sum] = number
	}
	return u.setNew(f.count, &ast.AssignStmt{TokPos: f.count.Pos(), Tok: token.DEFINE}, sum)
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
