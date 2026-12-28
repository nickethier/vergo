package core

import (
	"go/ast"
	"go/constant"
	"go/token"
	"go/types"
	"slices"

	"golang.org/x/tools/go/ssa"
)

// Code can add a function to a list on some paths only, as in
//
//	checks := []Check{NotEmpty}
//	if strict {
//		checks = append(checks, MaxLen(10))
//	}
//
// The copy knows every function that the list can have, in order. A number says
// whether the append ran, and variables have what the function keeps. A loop over
// the list tests the number before each such function.
//
// Every append runs at most once after the declaration of its list, and later
// ones come later in the source. So this works only outside loops, other than
// those that go around the declaration too.

// spareRoom is the memory behind the last element of a slice of functions that
// append made. Two appends to the same slice write the same place there, so only
// one of them has a model. For a map, used says that it has a second name.
type spareRoom struct {
	used bool
	by   ast.Expr // the append
	pass int      // copier.passes at that time
}

// variableSite is where the copy declares a variable with functions.
type variableSite struct {
	unit  *copyUnit
	pos   token.Pos
	loops int            // the loops around it
	maybe int            // copyUnit.maybe there
	later *ast.BlockStmt // gets the variables for appends on some paths
}

func (u *copyUnit) declaredHere(pos token.Pos) *variableSite {
	return &variableSite{unit: u, pos: pos, loops: u.loops(), maybe: u.maybe, later: &ast.BlockStmt{Lbrace: pos, Rbrace: pos}}
}

// loops counts the loops around the current statement, also outside of code that
// goes inline.
func (u *copyUnit) loops() int {
	n := 0
	for p := u; p != nil; p = p.inside {
		n += p.repeats
	}
	return n
}

// conditional reports whether the current statement may not run after the
// declaration at site, or run again. Without a site it is about the whole copy.
func (u *copyUnit) conditional(site *variableSite) bool {
	for p := u; p != nil; p = p.inside {
		if site != nil && p == site.unit {
			return p.maybe != site.maybe
		}
		if p.maybe != 0 || p.inside != nil && p.left {
			return true
		}
	}
	return false
}

// own notes that the copy made v.
func (u *copyUnit) own(v *types.Var) *types.Var {
	for p := u; p != nil; p = p.inside {
		p.owned[v] = true
	}
	return v
}

func (c *copier) declaration(v *types.Var, pos token.Pos) ast.Stmt {
	spec := &ast.ValueSpec{Names: []*ast.Ident{c.definition(v)}, Type: &ast.Ident{NamePos: pos, Name: "_"}}
	return &ast.DeclStmt{Decl: &ast.GenDecl{TokPos: pos, Tok: token.VAR, Specs: []ast.Spec{spec}}}
}

func (c *copier) assignment(v *types.Var, to ast.Expr, tok token.Token, pos token.Pos) ast.Stmt {
	var left *ast.Ident
	if tok == token.DEFINE {
		left = c.definition(v)
	} else {
		left = c.use(v, pos)
	}
	return &ast.AssignStmt{Lhs: []ast.Expr{left}, TokPos: pos, Tok: tok, Rhs: []ast.Expr{to}}
}

func (v *functionVar) guard(i int) *capture {
	if i < len(v.when) {
		return v.when[i]
	}
	return nil
}

func (v *functionVar) guarded() bool {
	return slices.ContainsFunc(v.when, func(c *capture) bool { return c != nil })
}

// lend is for code that gets the list or map from elsewhere. It only reads it.
func (v *functionVar) lend() {
	if v.room != nil {
		v.room = &spareRoom{used: true}
	}
}

// joined returns base with the elements of more. The call at is the append.
func (u *copyUnit) joined(base, more *functionVar, at ast.Expr) *functionVar {
	if len(more.elements) == 0 {
		return base
	}
	if r := base.room; r != nil {
		if r.used && (r.by != at || r.pass != u.c.passes) {
			u.fail(at.Pos(), "a second append to the same list of functions, which can overwrite the element that the first one added")
		}
		r.used, r.by, r.pass = true, at, u.c.passes
	}
	out := &functionVar{list: true, null: base.null, elements: slices.Concat(base.elements, more.elements), room: &spareRoom{}}
	if base.guarded() || more.guarded() {
		for i := range base.elements {
			out.when = append(out.when, base.guard(i))
		}
		for i := range more.elements {
			out.when = append(out.when, more.guard(i))
		}
	}
	for i := range out.elements {
		if out.guard(i) == nil {
			out.null = false
		}
	}
	return out
}

// appended returns the functions that the call e of append adds to a list.
func (u *copyUnit) appended(e *ast.CallExpr) *functionVar {
	if e.Ellipsis.IsValid() {
		return u.mustList(e.Args[1])
	}
	out := &functionVar{list: true}
	for _, a := range e.Args[1:] {
		out.elements = append(out.elements, u.mustValue(a, true))
	}
	return out
}

// selfAppend returns the call if e appends to the list to, such as xs for
// xs = append(xs, f).
func (u *copyUnit) selfAppend(to, e ast.Expr) *ast.CallExpr {
	return selfAppend(u.src.info, to, e)
}

func selfAppend(info *types.Info, to, e ast.Expr) *ast.CallExpr {
	c, ok := ast.Unparen(e).(*ast.CallExpr)
	if !ok || len(c.Args) < 2 || builtinName(info, c) != "append" || !samePath(info, to, c.Args[0]) {
		return nil
	}
	return c
}

// extend adds elements to a list or a map whose variable was declared at site.
// It evaluates what they keep now.
func (u *copyUnit) extend(from, more *functionVar, site *variableSite, at ast.Expr) (*functionVar, []ast.Stmt) {
	pos := at.Pos()
	add := func(more *functionVar) *functionVar {
		if from.mapped {
			return u.stored(from, more, pos)
		}
		return u.joined(from, more, at)
	}
	if !u.conditional(site) {
		kept, out := u.keep(more, pos)
		return add(kept), out
	}
	kept, out, later := u.later(more, site, pos, "a list or map of functions that grows in a loop")
	kept.when = nil
	for i := range kept.elements {
		v := later("present", types.Typ[types.Int])
		var yes ast.Expr = u.c.number(1, pos)
		if g := more.guard(i); g != nil {
			yes = g.expr()
		}
		out = append(out, u.c.assignment(v, yes, token.ASSIGN, pos))
		g := u.captured(v)
		kept.when = append(kept.when, &g)
	}
	return add(kept), out
}

// later returns functions that code on some paths only makes, for use after it.
// What they keep goes to variables from the declaration at site. The function
// that it returns makes another such variable.
func (u *copyUnit) later(more *functionVar, site *variableSite, pos token.Pos, repeats string) (*functionVar, []ast.Stmt, func(string, types.Type) *types.Var) {
	if site == nil || site.loops != u.loops() {
		u.fail(pos, repeats)
	}
	u.c.outlines.guards += len(more.elements)
	var out []ast.Stmt
	later := func(name string, t types.Type) *types.Var {
		v := u.own(types.NewVar(pos, u.pkg.pkg, name, t))
		site.later.List = append(site.later.List, u.c.declaration(v, pos))
		return v
	}
	kept := more.rebuild(func(c capture) capture {
		if c.stable && c.from == nil && c.part == nil {
			return c
		}
		if c.ref && !site.reaches(c.from) || c.part != nil {
			u.fail(pos, "a function that a branch makes for later use, and that shares a variable from inside the branch")
		}
		if c.ref {
			return c
		}
		v := later(captureName(c), c.typ)
		out = append(out, u.c.assignment(v, c.expr(), token.ASSIGN, pos))
		return u.captured(v)
	})
	return kept, out, later
}

// either returns the function of a variable after an assignment on some paths
// only, as in
//
//	run, ok := commands[name]
//	if !ok {
//		run = unknown
//	}
//
// A number says whether the assignment ran. The result is what it finds in a map
// with both functions, see function_tables.go.
func (u *copyUnit) either(old, next *functionValue, t types.Type, site *variableSite, at ast.Node) (*functionVar, []ast.Stmt) {
	pos := at.Pos()
	kept, out, later := u.later(&functionVar{elements: []*functionValue{next}}, site, pos, "a function variable that depends on a loop")
	v := later("assigned", types.Typ[types.Int])
	out = append(out, u.c.assignment(v, u.c.number(1, pos), token.ASSIGN, pos))
	which := u.captured(v)
	both := &functionVar{list: true, mapped: true, elements: []*functionValue{old, kept.elements[0]}}
	for i := range both.elements {
		both.keys = append(both.keys, mapEntryKey{value: constant.MakeInt64(int64(i))})
	}
	f := u.choiceOf(both, mapEntryKey{kept: &which}, types.Typ[types.Int], t, "", at)
	return &functionVar{elements: []*functionValue{f}}, out
}

// reaches reports whether the variable v of the copy exists where s is.
func (s *variableSite) reaches(v *types.Var) bool {
	for p := s.unit; p != nil; p = p.inside {
		if v != nil && v == p.local {
			return true // It is there from the start of the function.
		}
	}
	o := s.unit.origin[v]
	return o != nil && o.Pos() < s.pos
}

func (c *copier) number(n int64, pos token.Pos) ast.Expr {
	return c.constant(constant.MakeInt64(n), types.Typ[types.Int], pos)
}

// present is the condition that element i of the list is there, or nil if it
// always is.
func (u *copyUnit) present(known *functionVar, i int, pos token.Pos) ast.Expr {
	g := known.guard(i)
	if g == nil {
		return nil
	}
	return u.c.binary(g.expr(), token.NEQ, u.c.number(0, pos), types.Typ[types.Bool], pos)
}

// presence evaluates a test of such a number on a path that has set it. A loop
// over a list would double the paths at each test otherwise.
func (l *lowering) presence(env bindings, cond ssa.Value) (there, ok bool) {
	x, isTest := cond.(*ssa.BinOp)
	if !l.graph.copied || !isTest || x.Op != token.NEQ || !types.Identical(x.X.Type(), types.Typ[types.Int]) {
		return false, false
	}
	a, b := l.value(env, x.X), l.value(env, x.Y)
	if a == nil || b == nil || a.Op != "const" || b.Op != "const" {
		return false, false
	}
	return a.Value != b.Value, true
}

// size is the length of the list.
func (u *copyUnit) size(known *functionVar, pos token.Pos) ast.Expr {
	var sum ast.Expr
	fixed := int64(0)
	for i := range known.elements {
		if g := known.guard(i); g == nil {
			fixed++
		} else if sum == nil {
			sum = g.expr()
		} else {
			sum = u.c.binary(sum, token.ADD, g.expr(), types.Typ[types.Int], pos)
		}
	}
	if sum == nil {
		return u.c.number(fixed, pos)
	}
	if fixed != 0 {
		sum = u.c.binary(sum, token.ADD, u.c.number(fixed, pos), types.Typ[types.Int], pos)
	}
	return sum
}

// dynamicLength is len of a list whose length depends on a branch, or nil.
func (u *copyUnit) dynamicLength(x *ast.CallExpr) ast.Expr {
	if builtinName(u.src.info, x) != "len" || len(x.Args) != 1 {
		return nil
	}
	if known := u.listVariable(x.Args[0]); known != nil && known.guarded() {
		return u.size(known, x.Pos())
	}
	return nil
}

// isNil says whether a variable with functions is nil. ok is false if that
// depends on the run.
func (v *functionVar) isNil() (null, ok bool) {
	if v.list {
		return v.null, !v.null || !v.guarded()
	}
	e := v.elements[0]
	if e.code != nil && e.code.choice != nil {
		return false, false
	}
	return e.code == nil, true
}

// indexLoop finds a loop such as
//
//	for i := len(fs) - 1; i >= 0; i-- { … fs[i] … }
//
// over a known list. It returns the list and the variable, or nil.
func (u *copyUnit) indexLoop(x *ast.ForStmt) (known *functionVar, index *types.Var, list ast.Expr, back bool) {
	info := u.src.info
	first, ok := x.Init.(*ast.AssignStmt)
	if !ok || first.Tok != token.DEFINE || len(first.Lhs) != 1 || len(first.Rhs) != 1 {
		return
	}
	id, ok := first.Lhs[0].(*ast.Ident)
	if !ok {
		return
	}
	i, ok := info.Defs[id].(*types.Var)
	if !ok || u.uses.assigned[i] != 2 || u.uses.shared[i] || !types.Identical(i.Type(), types.Typ[types.Int]) {
		return
	}
	isIndex := func(e ast.Expr) bool {
		id, ok := ast.Unparen(e).(*ast.Ident)
		return ok && info.Uses[id] == i
	}
	number := func(e ast.Expr, n int64) bool {
		v := info.Types[e].Value
		return v != nil && v.ExactString() == constant.MakeInt64(n).ExactString()
	}
	length := func(e ast.Expr) ast.Expr {
		c, ok := ast.Unparen(e).(*ast.CallExpr)
		if !ok || builtinName(info, c) != "len" {
			return nil
		}
		return c.Args[0]
	}
	step, ok := x.Post.(*ast.IncDecStmt)
	cond, compares := x.Cond.(*ast.BinaryExpr)
	if !ok || !compares || !isIndex(step.X) || !isIndex(cond.X) {
		return
	}
	switch {
	case step.Tok == token.INC && number(first.Rhs[0], 0) && cond.Op == token.LSS:
		list = length(cond.Y)
	case step.Tok == token.DEC && (cond.Op == token.GEQ && number(cond.Y, 0) || cond.Op == token.GTR && number(cond.Y, -1)):
		last, ok := ast.Unparen(first.Rhs[0]).(*ast.BinaryExpr)
		if !ok || last.Op != token.SUB || !number(last.Y, 1) {
			return
		}
		list, back = length(last.X), true
	}
	if list == nil {
		return nil, nil, nil, false
	}
	return u.listVariable(list), i, list, back
}

// listIterator returns the list that a loop such as
//
//	for i, f := range slices.Backward(fs)
//
// goes over, or nil. If values is set, the loop has no index.
func listIterator(info *types.Info, x *ast.RangeStmt) (list ast.Expr, back, values bool) {
	c, name := libraryCall(info, x.X)
	if c == nil || len(c.Args) != 1 || !isFunctionList(info.TypeOf(c.Args[0])) && !isStructList(info.TypeOf(c.Args[0])) {
		return nil, false, false
	}
	switch name {
	case "slices.All", "slices.Backward", "slices.Values":
		return c.Args[0], name == "slices.Backward", name == "slices.Values"
	}
	return nil, false, false
}

// writesOutLoop reports whether s is a loop over functions that are known, other
// than those of an iterator.
func (u *copyUnit) writesOutLoop(s ast.Stmt) bool {
	switch x := s.(type) {
	case *ast.RangeStmt:
		list, _, _ := listIterator(u.src.info, x)
		if list == nil {
			list = x.X
		}
		return isFunctionList(u.src.info.TypeOf(list)) || isStructList(u.src.info.TypeOf(list)) && u.listVariable(list) != nil && u.rangesOver(x)
	case *ast.ForStmt:
		known, _, _, _ := u.indexLoop(x)
		return known != nil
	}
	return false
}

// changesList reports whether code in body assigns to the list.
func changesList(info *types.Info, body ast.Node, list ast.Expr) bool {
	found := false
	ast.Inspect(body, func(n ast.Node) bool {
		if x, ok := n.(*ast.AssignStmt); ok {
			found = found || slices.ContainsFunc(x.Lhs, func(e ast.Expr) bool { return samePath(info, e, list) })
		}
		return !found
	})
	return found
}

// listPosition is the place that the index of a loop has in a list with elements
// that may not be there.
type listPosition struct {
	at    int
	known *functionVar
}

// in reports whether the index selects the same place in another list, which
// can be longer.
func (p *listPosition) in(u *copyUnit, list *functionVar) bool {
	if p.at >= len(list.elements) {
		return false
	}
	for i := range p.at + 1 {
		a, b := p.known.elements[i], list.elements[i]
		if a != b && (a.code != b.code || !slices.EqualFunc(a.captures, b.captures, u.c.sameCapture)) {
			return false
		}
		v, w := p.known.guard(i), list.guard(i)
		if (v == nil) != (w == nil) || v != nil && !u.c.sameCapture(*v, *w) {
			return false
		}
	}
	return true
}

// sameCapture reports whether two captures always have the same value.
func (c *copier) sameCapture(a, b capture) bool {
	if !a.stable || !b.stable || a.from != b.from || a.ref != b.ref || a.part != nil || b.part != nil {
		return false
	}
	if a.from != nil {
		return true
	}
	x, y := c.info.Types[a.expr()].Value, c.info.Types[b.expr()].Value
	return x != nil && y != nil && x.Kind() == y.Kind() && constant.Compare(x, token.EQL, y)
}
