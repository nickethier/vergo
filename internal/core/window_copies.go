package core

import (
	"go/ast"
	"go/parser"
	"go/token"
	"go/types"
	"slices"
)

// The copies of changed_lists.go also write out copy, and calls that change a
// part of a list. The statement copy(xs[i:], from) becomes
//
//	at := i
//	old := append([]T(nil), from...)
//	n := min(len(xs[at:]), len(old))
//	rest := append([]T(nil), xs[at+n:]...)
//	xs = append(append(xs[:at], old[:n]...), rest...)
//
// This does the same in Go, also if from is a part of xs: both appends stay
// within the capacity of xs, so they write to its memory, and xs is the same slice
// as before. checkOwnedSlices sees that they write over elements, as for any other
// append to a shorter part.
//
// A call such as sort.Ints(xs[i:]) gets a new list with these elements, which the
// code then copies back. This is right only if the call can do nothing with the
// list but read and change its elements, see onlyElements.

// typedPart is what a name in the source for typed stands for.
type typedPart struct {
	t    types.Type
	make func() ast.Expr
}

// typed makes the expression with this source, in which names stand for parts.
func (u *copyUnit) typed(source string, pos token.Pos, parts map[string]typedPart) ast.Expr {
	pkg := types.NewPackage("typed", "typed")
	for name, p := range parts {
		pkg.Scope().Insert(types.NewVar(token.NoPos, pkg, name, p.t))
	}
	root, err := parser.ParseExpr(source)
	if err != nil {
		panic(err) // The sources are constants in this file.
	}
	info := &types.Info{Types: map[ast.Expr]types.TypeAndValue{}, Uses: map[*ast.Ident]types.Object{}}
	if err := types.CheckExpr(token.NewFileSet(), pkg, token.NoPos, root, info); err != nil {
		u.fail(pos, "a list that Vergo cannot copy: "+err.Error())
	}
	var build func(e ast.Expr) ast.Expr
	build = func(e ast.Expr) ast.Expr {
		var out ast.Expr
		switch x := e.(type) {
		case nil:
			return nil
		case *ast.Ident:
			if p, ok := parts[x.Name]; ok {
				return p.make()
			}
			id := &ast.Ident{NamePos: pos, Name: x.Name}
			u.c.info.Uses[id] = info.Uses[x]
			out = id
		case *ast.BasicLit:
			out = &ast.BasicLit{ValuePos: pos, Kind: x.Kind, Value: x.Value}
		case *ast.BinaryExpr:
			out = &ast.BinaryExpr{X: build(x.X), OpPos: pos, Op: x.Op, Y: build(x.Y)}
		case *ast.SliceExpr:
			out = &ast.SliceExpr{X: build(x.X), Lbrack: pos, Low: build(x.Low), High: build(x.High), Rbrack: pos}
		case *ast.CallExpr:
			c := &ast.CallExpr{Fun: build(x.Fun), Lparen: pos, Rparen: pos}
			for _, a := range x.Args {
				c.Args = append(c.Args, build(a))
			}
			if x.Ellipsis.IsValid() {
				c.Ellipsis = pos
			}
			out = c
		default:
			panic("unexpected expression")
		}
		u.c.info.Types[out] = info.Types[e]
		return out
	}
	return build(root)
}

// newPart declares a variable with this value.
func (u *copyUnit) newPart(name string, value ast.Expr, t types.Type, pos token.Pos) (ast.Stmt, typedPart) {
	v := u.own(types.NewVar(pos, u.pkg.pkg, name, t))
	return u.c.assignment(v, value, token.DEFINE, pos), typedPart{t, func() ast.Expr { return u.c.use(v, pos) }}
}

// listWindow is a part of a list in a variable or a field.
type listWindow struct {
	list  typedPart
	at    typedPart
	upper *typedPart // nil if it goes to the end
	pos   token.Pos
	// before evaluates the bounds, for an argument.
	before []ast.Stmt
}

// windowOf returns the part of a list that e names, and the statements that
// evaluate its bounds. It returns nil if e is something else.
func (u *copyUnit) windowOf(e ast.Expr) (*listWindow, []ast.Stmt) {
	info := u.src.info
	pos := e.Pos()
	x, cut := ast.Unparen(e).(*ast.SliceExpr)
	list := ast.Unparen(e)
	if cut {
		list = ast.Unparen(x.X)
	}
	if !isPath(info, list) || cut && x.Max != nil {
		return nil, nil
	}
	t := u.typ(info.TypeOf(list), pos)
	if _, ok := t.Underlying().(*types.Slice); !ok {
		return nil, nil
	}
	integer := types.Typ[types.Int]
	w := &listWindow{list: typedPart{t, func() ast.Expr { return u.expr(list) }}, pos: pos}
	w.at = typedPart{integer, func() ast.Expr { return u.c.number(0, pos) }}
	if !cut {
		return w, nil
	}
	var out []ast.Stmt
	bound := func(name string, e ast.Expr) (typedPart, bool) {
		if n := info.Types[e].Value; n != nil {
			return typedPart{integer, func() ast.Expr { return u.c.constant(n, integer, pos) }}, true
		}
		if !types.Identical(u.typ(info.TypeOf(e), pos), integer) {
			return typedPart{}, false
		}
		s, p := u.newPart(name, u.expr(e), integer, pos)
		out = append(out, s)
		return p, true
	}
	if x.Low != nil {
		p, ok := bound("at", x.Low)
		if !ok {
			return nil, nil
		}
		w.at = p
	}
	if x.High != nil {
		p, ok := bound("upper", x.High)
		if !ok {
			return nil, nil
		}
		w.upper = &p
	}
	return w, out
}

// windowParts are the names for typed. The source of the part is in part.
func (u *copyUnit) windowParts(w *listWindow) (parts map[string]typedPart, part string) {
	parts = map[string]typedPart{"xs": w.list, "at": w.at, "none": {w.list.t, func() ast.Expr { return u.c.null(w.list.t, w.pos) }}}
	if w.upper == nil {
		return parts, "xs[at:]"
	}
	parts["upper"] = *w.upper
	return parts, "xs[at:upper]"
}

// copyInto copies the new list old to w. It returns the statements, and the
// number of elements.
func (u *copyUnit) copyInto(w *listWindow, old typedPart) ([]ast.Stmt, typedPart) {
	parts, part := u.windowParts(w)
	parts["old"] = old
	count, n := u.newPart("n", u.typed("min(len("+part+"), len(old))", w.pos, parts), types.Typ[types.Int], w.pos)
	parts["n"] = n
	tail, rest := u.newPart("rest", u.typed("append(none, xs[at+n:]...)", w.pos, parts), w.list.t, w.pos)
	parts["rest"] = rest
	set := &ast.AssignStmt{Lhs: []ast.Expr{w.list.make()}, TokPos: w.pos, Tok: token.ASSIGN, Rhs: []ast.Expr{u.typed("append(append(xs[:at], old[:n]...), rest...)", w.pos, parts)}}
	return []ast.Stmt{count, tail, set}, n
}

// copyCall writes out a call of copy. It returns nil if the call is something
// else, or changes a list that is not in a variable or a field.
func (u *copyUnit) copyCall(call *ast.CallExpr) ([]ast.Stmt, *typedPart) {
	if !u.c.more.lists || builtinName(u.src.info, call) != "copy" {
		return nil, nil
	}
	if out, n := u.moved(call); n != nil {
		return out, n
	}
	w, out := u.windowOf(call.Args[0])
	if w == nil {
		return nil, nil
	}
	parts, _ := u.windowParts(w)
	from := u.expr(call.Args[1])
	t := u.typ(u.src.info.TypeOf(call.Args[1]), w.pos)
	parts["from"] = typedPart{t, func() ast.Expr { return from }}
	first, old := u.newPart("old", u.typed("append(none, from...)", w.pos, parts), w.list.t, w.pos)
	more, n := u.copyInto(w, old)
	return append(append(out, first), more...), &n
}

// moved writes out a call that moves the end of a list by one place, which makes
// room for an element or closes a gap:
//
//	copy(xs[i+1:], xs[i:])  // rest := append([]T(nil), xs[i:len(xs)-1]...); xs = append(xs[:i+1], rest...)
//	copy(xs[i:], xs[i+1:])  // last := append([]T(nil), xs[len(xs)-1:]...); xs = append(append(xs[:i], xs[i+1:]...), last...)
//
// These panic for the same i. The model has the list fewer times than with
// copyInto. It returns nil for another call.
func (u *copyUnit) moved(call *ast.CallExpr) ([]ast.Stmt, *typedPart) {
	info := u.src.info
	to, ok := ast.Unparen(call.Args[0]).(*ast.SliceExpr)
	if !ok || to.High != nil || to.Low == nil {
		return nil, nil
	}
	from, ok := ast.Unparen(call.Args[1]).(*ast.SliceExpr)
	if !ok || from.High != nil || from.Low == nil || !samePath(info, to.X, from.X) {
		return nil, nil
	}
	next := func(a, b ast.Expr) bool { // a is b+1, and b is a variable
		sum, ok := ast.Unparen(a).(*ast.BinaryExpr)
		if !ok || sum.Op != token.ADD || info.Types[sum.Y].Value == nil || info.Types[sum.Y].Value.ExactString() != "1" {
			return false
		}
		id, ok := ast.Unparen(b).(*ast.Ident)
		return ok && samePath(info, sum.X, id)
	}
	opens := next(to.Low, from.Low)
	part := to
	if opens {
		part = from
	} else if !next(from.Low, to.Low) {
		return nil, nil
	}
	w, out := u.windowOf(part)
	if w == nil {
		return nil, nil
	}
	parts, _ := u.windowParts(w)
	count, n := u.newPart("n", u.typed("len(xs)-at-1", w.pos, parts), types.Typ[types.Int], w.pos)
	kept, whole := "append(none, xs[len(xs)-1:]...)", "append(append(xs[:at], xs[at+1:]...), rest...)"
	if opens {
		kept, whole = "append(none, xs[at:len(xs)-1]...)", "append(xs[:at+1], rest...)"
	}
	first, rest := u.newPart("rest", u.typed(kept, w.pos, parts), w.list.t, w.pos)
	parts["rest"] = rest
	set := &ast.AssignStmt{Lhs: []ast.Expr{w.list.make()}, TokPos: w.pos, Tok: token.ASSIGN, Rhs: []ast.Expr{u.typed(whole, w.pos, parts)}}
	return append(out, first, count, set), &n
}

// copyExpr writes out a call of copy whose result the statement uses.
func (u *copyUnit) copyExpr(call *ast.CallExpr) ast.Expr {
	if !u.c.more.lists || builtinName(u.src.info, call) != "copy" || !u.canHoist(call) {
		return nil
	}
	out, n := u.copyCall(call)
	if n == nil {
		return nil
	}
	u.pending = append(u.pending, out...)
	u.hoist(call)
	return n.make()
}

func (u *copyUnit) hoist(call *ast.CallExpr) {
	if u.hoisted == nil {
		u.hoisted = map[ast.Expr]bool{}
	}
	u.hoisted[call] = true
}

// ownPart makes a list with the elements of w. It returns the statements before
// and after the code that changes it.
func (u *copyUnit) ownPart(w *listWindow) (before ast.Stmt, own typedPart, after []ast.Stmt) {
	parts, part := u.windowParts(w)
	before, own = u.newPart("part", u.typed("append(none, "+part+"...)", w.pos, parts), w.list.t, w.pos)
	after, _ = u.copyInto(w, own)
	return before, own, after
}

// windowArgument is for an argument such as xs[i:] of a helper whose code goes
// where the call is. It returns nil if the helper gets the slice itself.
func (u *copyUnit) windowArgument(code *functionCode, p types.Object, call *ast.CallExpr, e ast.Expr) *listWindow {
	if !u.c.more.lists || p == nil || code.lit != nil || code.decl == nil || !u.c.table.onlyElements(code.fn, p) {
		return nil
	}
	if _, ok := ast.Unparen(e).(*ast.SliceExpr); !ok {
		return nil
	}
	info := u.src.info
	// Nothing else may lead to the list, and nothing may see a call that stops in
	// the middle.
	args := slices.Clone(call.Args)
	if x, ok := callee(call).(*ast.SelectorExpr); ok && info.Selections[x] != nil {
		args = append(args, x.X)
	}
	if slices.ContainsFunc(args, func(a ast.Expr) bool { return a != e && !holdsNoMemory(u.typ(info.TypeOf(a), a.Pos())) }) {
		return nil
	}
	if slices.ContainsFunc(tupleTypes(code.sig.Results()), func(t types.Type) bool { return !holdsNoMemory(t) }) {
		return nil
	}
	for n := u; n != nil; n = n.inside {
		if defers(n.decl) {
			return nil
		}
	}
	w, before := u.windowOf(e)
	if w == nil || !types.Identical(w.list.t, substitutedType(p.Type(), code)) {
		return nil
	}
	w.before = before
	return w
}

func substitutedType(t types.Type, code *functionCode) types.Type {
	if len(code.subst) == 0 {
		return t
	}
	return substitute(t, code.subst)
}

// holdsNoMemory reports whether a value of type t leads to no memory that code
// can change.
func holdsNoMemory(t types.Type) bool {
	switch x := t.Underlying().(type) {
	case *types.Basic:
		return x.Kind() != types.UnsafePointer
	case *types.Array:
		return holdsNoMemory(x.Elem())
	case *types.Struct:
		for f := range x.Fields() {
			if !holdsNoMemory(f.Type()) {
				return false
			}
		}
		return true
	}
	return false
}

func defers(decl *ast.FuncDecl) bool {
	found := false
	ast.Inspect(decl, func(n ast.Node) bool {
		_, ok := n.(*ast.DeferStmt)
		found = found || ok
		return !found
	})
	return found
}

// onlyElements reports whether f uses its parameter p only to read and change its
// elements, for its length, and for functions that do the same with it.
func (t *sourceTable) onlyElements(f *types.Func, p types.Object) bool {
	if known, ok := t.elements[p]; ok {
		return known
	}
	if t.elements == nil {
		t.elements = map[types.Object]bool{}
	}
	t.elements[p] = false // for a function that calls itself
	src, decl := t.declaration(f)
	if decl == nil {
		return false
	}
	info := src.info
	uses, fine := 0, 0
	is := func(e ast.Expr) bool {
		id, ok := ast.Unparen(e).(*ast.Ident)
		return ok && info.Uses[id] == p
	}
	ast.Inspect(decl.Body, func(n ast.Node) bool {
		switch x := n.(type) {
		case *ast.FuncLit:
			// A comparison reads elements. Any other literal could keep the list.
			return true
		case *ast.UnaryExpr:
			if at, ok := ast.Unparen(x.X).(*ast.IndexExpr); ok && x.Op == token.AND && is(at.X) {
				uses++ // The address leads to the list.
			}
		case *ast.Ident:
			if info.Uses[x] == p {
				uses++
			}
		case *ast.IndexExpr:
			if is(x.X) {
				fine++
			}
		case *ast.RangeStmt:
			if is(x.X) {
				fine++
			}
		case *ast.CallExpr:
			g := staticFunction(info, callee(x))
			for i, a := range x.Args {
				switch {
				case !is(a):
				case builtinName(info, x) == "len" || builtinName(info, x) == "copy", i == 0 && sorterOf(g) != "" && sorters[sorterOf(g)].order != compaction:
					fine++
				case g != nil && !g.Signature().Variadic() && i < g.Origin().Signature().Params().Len() && t.onlyElements(g, g.Origin().Signature().Params().At(i)):
					fine++
				}
			}
		}
		return true
	})
	uses2 := src.variableUses(decl)
	t.elements[p] = uses == fine && uses2.assigned[p] == 1 && !uses2.shared[p] && !(uses2.captured[p] && !onlySorts(info, decl, p))
	return t.elements[p]
}

// onlySorts reports whether p is in no function literal but the comparison of a
// sort function.
func onlySorts(info *types.Info, decl *ast.FuncDecl, p types.Object) bool {
	ok := true
	ast.Inspect(decl.Body, func(n ast.Node) bool {
		if x, isCall := n.(*ast.CallExpr); isCall && sorterOf(staticFunction(info, callee(x))) != "" {
			return false
		}
		if lit, isLit := n.(*ast.FuncLit); isLit {
			ast.Inspect(lit, func(n ast.Node) bool {
				id, isIdent := n.(*ast.Ident)
				ok = ok && !(isIdent && info.Uses[id] == p)
				return ok
			})
		}
		return ok
	})
	return ok
}

// ownComparison reports whether a call of a sort function has no comparison, or
// one that uses no variable around it. It could see how the elements move.
func (u *copyUnit) ownComparison(call *ast.CallExpr) bool {
	for _, a := range call.Args[1:] {
		found := false
		ast.Inspect(a, func(n ast.Node) bool {
			id, ok := n.(*ast.Ident)
			if v, isVar := u.src.info.Uses[id].(*types.Var); ok && isVar && !v.IsField() && !within(a, v.Pos()) {
				found = true
			}
			return !found
		})
		if found {
			return false
		}
	}
	return true
}

// changesPart reports whether a call sorts a part of a list, as in
// sort.Ints(xs[i:]).
func changesPart(info *types.Info, x *ast.CallExpr) bool {
	if sorterOf(staticFunction(info, callee(x))) == "" || len(x.Args) == 0 {
		return false
	}
	_, cut := ast.Unparen(x.Args[0]).(*ast.SliceExpr)
	return cut
}

// filled writes out the statements at the start of list if they make a list and
// fill it from one or two others:
//
//	out := make([]T, len(a)+len(b))
//	copy(out[copy(out, a):], b)
//
// The last statement can also be copy(out, a) and then copy(out[len(a):], b).
// Every element is copied, so this is
//
//	out := make([]T, len(a)+len(b))
//	out = append(append(out[:0], a...), b...)
//
// The model of copyInto would be right, but it has the list many times.
func (u *copyUnit) filled(list []ast.Stmt) ([]ast.Stmt, int) {
	if !u.c.more.lists || len(list) < 2 {
		return nil, 0
	}
	info := u.src.info
	set, ok := list[0].(*ast.AssignStmt)
	if !ok || len(set.Lhs) != 1 || len(set.Rhs) != 1 || set.Tok != token.DEFINE && set.Tok != token.ASSIGN {
		return nil, 0
	}
	out, ok := set.Lhs[0].(*ast.Ident)
	size, isCall := ast.Unparen(set.Rhs[0]).(*ast.CallExpr)
	if !ok || !isCall || info.ObjectOf(out) == nil || builtinName(info, size) != "make" || len(size.Args) != 2 {
		return nil, 0
	}
	is := func(e ast.Expr) bool {
		id, ok := ast.Unparen(e).(*ast.Ident)
		return ok && info.Uses[id] == info.ObjectOf(out)
	}
	leads := func(e ast.Expr) bool {
		found := false
		ast.Inspect(e, func(n ast.Node) bool {
			if id, ok := n.(*ast.Ident); ok && info.Uses[id] == info.ObjectOf(out) {
				found = true
			}
			return !found
		})
		return found
	}
	same := func(a, b ast.Expr) bool { return samePath(info, a, b) }
	lengthOf := func(e ast.Expr) ast.Expr {
		c, ok := ast.Unparen(e).(*ast.CallExpr)
		if !ok || builtinName(info, c) != "len" || !isPath(info, ast.Unparen(c.Args[0])) || leads(c.Args[0]) {
			return nil
		}
		return ast.Unparen(c.Args[0])
	}
	copied := func(s ast.Stmt) *ast.CallExpr {
		x, ok := s.(*ast.ExprStmt)
		if !ok {
			return nil
		}
		c, ok := ast.Unparen(x.X).(*ast.CallExpr)
		if !ok || builtinName(info, c) != "copy" {
			return nil
		}
		return c
	}
	first := copied(list[1])
	if first == nil {
		return nil, 0
	}
	var from []ast.Expr
	used := 2
	if a := lengthOf(size.Args[1]); a != nil {
		if !is(first.Args[0]) || !same(first.Args[1], a) {
			return nil, 0
		}
		from = []ast.Expr{first.Args[1]}
	} else {
		sum, ok := ast.Unparen(size.Args[1]).(*ast.BinaryExpr)
		if !ok || sum.Op != token.ADD {
			return nil, 0
		}
		a, b := lengthOf(sum.X), lengthOf(sum.Y)
		if a == nil || b == nil {
			return nil, 0
		}
		second := first
		if is(first.Args[0]) && len(list) > 2 {
			if second = copied(list[2]); second == nil {
				return nil, 0
			}
			used = 3
		}
		rest, ok := ast.Unparen(second.Args[0]).(*ast.SliceExpr)
		if !ok || !is(rest.X) || rest.Low == nil || rest.High != nil {
			return nil, 0
		}
		if used == 3 {
			if at := lengthOf(rest.Low); at == nil || !same(at, first.Args[1]) {
				return nil, 0
			}
		} else if first, ok = ast.Unparen(rest.Low).(*ast.CallExpr); !ok || builtinName(info, first) != "copy" || !is(first.Args[0]) {
			return nil, 0
		}
		from = []ast.Expr{first.Args[1], second.Args[1]}
		if !(same(from[0], a) && same(from[1], b)) && !(same(from[0], b) && same(from[1], a)) {
			return nil, 0
		}
	}
	pos := list[1].Pos()
	done := u.stmt(set)
	parts := map[string]typedPart{"xs": {u.typ(info.TypeOf(out), pos), func() ast.Expr { return u.expr(first.Args[0]) }}}
	source := "xs[:0]"
	for i, e := range from {
		name := []string{"a", "b"}[i]
		parts[name] = typedPart{u.typ(info.TypeOf(e), pos), func() ast.Expr { return u.expr(e) }}
		source = "append(" + source + ", " + name + "...)"
	}
	return append(done, &ast.AssignStmt{Lhs: []ast.Expr{parts["xs"].make()}, TokPos: pos, Tok: token.ASSIGN, Rhs: []ast.Expr{u.typed(source, pos, parts)}}), used
}
