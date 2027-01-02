package core

import (
	"go/ast"
	"go/constant"
	"go/token"
	"go/types"
	"slices"
	"strings"
)

// Go visits the entries of a map in any order. A loop over a map that the
// function made, or that a call returned, is refused for that reason, because
// the model has them in one order only, see map_range.go. Some loops do the same
// for every order:
//
//	for k, v := range export(xs) {
//		if v == "" || !strings.HasPrefix(k, "app.") {
//			return false
//		}
//	}
//
// The copy of such a loop goes over a list of the keys, in the order of the
// model:
//
//	m := export(xs)
//	for _, k := range AnyKeys(m) {
//		v := m[k]
//		...
//	}
//
// The order makes no difference if no pass can see an earlier one, every
// expression has a value without a panic or an effect, and
//
//   - all ways to leave the loop early do the same, which does not depend on the
//     entry, such as return false or { found = true; break }, and
//   - what a pass changes outside of the loop is the same constant every time, or
//     a sum of whole numbers, or the least or greatest value, or the like. With a
//     break, only what comes right before it. For maps and lists, see
//     order_writes.go.
//
// A pass can also follow a pointer that may be nil if no pass leaves the loop:
// Go then panics in every order.
type orderCheck struct {
	u       *copyUnit
	loop    *ast.RangeStmt
	exits   map[string]bool // the ways to leave the loop
	breaks  bool
	changes map[types.Object]string // what the loop does to each variable
	loose   bool                    // a change that does not come right before a break
	sorted  []types.Object          // the lists that the code sorts right after the loop
	placed  placed
	panics  bool                 // a pass can follow a nil pointer
	reads   map[types.Object]int // how often extreme values read a variable from around the loop
}

// ownMapLoop reports whether x loops over a map that a call returns or that a
// variable declared in body has. Parameters are for map_range.go, unless
// moreCopies.orders is set.
func ownMapLoop(info *types.Info, x *ast.RangeStmt, body ast.Node) bool {
	t := info.TypeOf(x.X)
	if t == nil || x.Key != nil && x.Tok != token.DEFINE {
		return false
	}
	m, ok := t.Underlying().(*types.Map)
	if !ok || !foundAgain(m.Key()) {
		return false
	}
	switch e := ast.Unparen(x.X).(type) {
	case *ast.CallExpr:
		return !info.Types[e.Fun].IsType()
	case *ast.Ident:
		o, ok := info.Uses[e].(*types.Var)
		return ok && within(body, o.Pos())
	}
	return false
}

// foundAgain is false for a floating-point number. A NaN is in the map, but
// looking it up does not find it.
func foundAgain(t types.Type) bool {
	b, ok := t.Underlying().(*types.Basic)
	return ok && b.Info()&(types.IsString|types.IsInteger|types.IsBoolean) != 0
}

// anyOrder copies a loop over a map if its order makes no difference, or returns
// nil.
func (u *copyUnit) anyOrder(x *ast.RangeStmt) []ast.Stmt { return u.anyOrderBefore(x, nil) }

func (u *copyUnit) anyOrderBefore(x *ast.RangeStmt, sorted []types.Object) []ast.Stmt {
	if !u.c.generic {
		return nil
	}
	own := ownMapLoop(u.src.info, x, u.decl.Body)
	if id, ok := ast.Unparen(x.X).(*ast.Ident); !own && (!ok || !u.isInput(id)) {
		return nil
	}
	c := &orderCheck{u: u, loop: x, exits: map[string]bool{}, changes: map[types.Object]string{}, reads: map[types.Object]int{}, sorted: sorted}
	if !c.block(x.Body.List) || len(c.exits) > 1 || c.breaks && c.loose || !c.unread() || c.panics && (len(c.exits) != 0 || defers(u.decl)) {
		return nil
	}
	if out := c.copiesAll(); out != nil || !own && !u.c.more.orders {
		return out // See map_range.go for the other loops over a parameter.
	}
	return u.byKeys(x, x.X, func() *ast.BlockStmt { return u.body(x.Body) })
}

// byKeys visits each key of from once. The caller checks that the order
// makes no difference and that no iteration changes the source map.
func (u *copyUnit) byKeys(x *ast.RangeStmt, fromExpr ast.Expr, body func() *ast.BlockStmt) []ast.Stmt {
	info, pos := u.src.info, x.Pos()
	from := u.expr(fromExpr)
	t := u.typ(info.TypeOf(x.X), pos)
	m := types.NewVar(pos, u.pkg.pkg, "entries", t)
	before := append(u.take(), &ast.AssignStmt{Lhs: []ast.Expr{u.c.definition(m)}, TokPos: pos, Tok: token.DEFINE, Rhs: []ast.Expr{from}})
	stand := &ast.Ident{NamePos: x.X.Pos(), Name: m.Name()}
	source := func(e ast.Expr) *types.Var {
		if id, ok := e.(*ast.Ident); ok && id.Name != "_" {
			return u.variable(info.Defs[id].(*types.Var))
		}
		return nil
	}
	k := source(x.Key)
	if k == nil {
		k = types.NewVar(pos, u.pkg.pkg, "key", t.Underlying().(*types.Map).Key())
	}
	keys := u.keysOf(m, t, stand, x)
	out := &ast.RangeStmt{For: x.For, TokPos: x.TokPos, Tok: token.DEFINE, Range: x.Range, X: keys, Key: &ast.Ident{NamePos: pos, Name: "_"}, Value: u.c.definition(k)}
	var first []ast.Stmt
	if v := source(x.Value); v != nil {
		read := &ast.IndexExpr{X: u.c.use(m, x.X.Pos()), Lbrack: x.X.Pos(), Index: u.c.use(k, x.X.Pos()), Rbrack: x.X.Pos()}
		u.c.info.Types[read] = types.TypeAndValue{Type: v.Type()}
		first = []ast.Stmt{&ast.AssignStmt{Lhs: []ast.Expr{u.c.definition(v)}, TokPos: pos, Tok: token.DEFINE, Rhs: []ast.Expr{read}}}
	}
	u.inner(true, func() { out.Body = body() })
	out.Body.List = append(first, out.Body.List...)
	return []ast.Stmt{&ast.BlockStmt{Lbrace: pos, List: append(before, out), Rbrace: x.End()}}
}

// defers reports whether the code of n has a defer statement, which can recover.
func defers(n ast.Node) bool {
	found := false
	ast.Inspect(n, func(n ast.Node) bool {
		_, ok := n.(*ast.DeferStmt)
		found = found || ok
		return !found
	})
	return found
}

// keysOf returns AnyKeys(m).
func (u *copyUnit) keysOf(m *types.Var, t types.Type, id *ast.Ident, x *ast.RangeStmt) ast.Expr {
	f := u.c.table.sortFunctions(u.c.fset).Scope().Lookup(sortKeys).(*types.Func)
	s := t.Underlying().(*types.Map)
	value := &functionValue{code: u.c.declared(f, []types.Type{t, s.Key(), s.Elem()}, nil, x.Pos())}
	old := u.ready
	defer func() { u.ready = old }()
	u.ready = map[ast.Expr]ast.Expr{id: u.c.use(m, id.Pos())}
	at := &ast.CallExpr{Fun: id, Lparen: x.X.Pos(), Args: []ast.Expr{id}, Rparen: x.X.End()}
	fn, args, sig := u.bindCopy(value, at)
	call := &ast.CallExpr{Fun: fn, Lparen: at.Lparen, Args: args, Rparen: at.Rparen}
	u.c.info.Types[call] = types.TypeAndValue{Type: sig.Results().At(0).Type()}
	return call
}

func (c *orderCheck) block(list []ast.Stmt) bool {
	for i := 0; i < len(list); i++ {
		s := list[i]
		// { found = true; break }
		if n := len(list) - 1; i <= n && isBreak(list[n]) && !slices.ContainsFunc(list[i:n], func(s ast.Stmt) bool { _, ok := s.(*ast.AssignStmt); return !ok }) {
			return c.leaves(list[i:n])
		}
		if i+1 < len(list) && c.places(s, list[i+1]) {
			i++
			continue
		}
		if !c.stmt(s) {
			return false
		}
	}
	return true
}

func isBreak(s ast.Stmt) bool {
	b, ok := s.(*ast.BranchStmt)
	return ok && b.Tok == token.BREAK && b.Label == nil
}

// leaves checks assignments before a break. All must set constants, because
// other passes do not run them.
func (c *orderCheck) leaves(list []ast.Stmt) bool {
	exit := []string{"break"}
	for _, s := range list {
		x := s.(*ast.AssignStmt)
		if x.Tok == token.DEFINE || c.inner(x.Lhs) {
			if !c.stmt(x) {
				return false
			}
			continue
		}
		o, what := c.change(x)
		if o == nil || !strings.HasPrefix(what, "=") {
			return false
		}
		if old, ok := c.changes[o]; ok && old != what {
			return false
		}
		c.changes[o] = what
		exit = append(exit, o.Name()+what)
	}
	slices.Sort(exit)
	c.exits[strings.Join(exit, ";")], c.breaks = true, true
	return true
}

func (c *orderCheck) stmt(s ast.Stmt) bool {
	info := c.u.src.info
	switch x := s.(type) {
	case *ast.EmptyStmt:
		return true
	case *ast.BlockStmt:
		return c.block(x.List)
	case *ast.IfStmt:
		if o, what := c.extreme(x); o != nil {
			c.reads[o]++
			return c.combines(o, what)
		}
		return (x.Init == nil || c.stmt(x.Init)) && c.total(x.Cond) && c.block(x.Body.List) && (x.Else == nil || c.stmt(x.Else))
	case *ast.BranchStmt:
		return x.Tok == token.CONTINUE && x.Label == nil
	case *ast.ReturnStmt:
		exit := "return"
		for _, e := range x.Results {
			tv := info.Types[e]
			switch {
			case tv.Value != nil:
				exit += " " + tv.Value.ExactString()
			case tv.IsNil():
				exit += " nil"
			default:
				return false
			}
		}
		if len(x.Results) == 0 && c.u.decl.Type.Results.NumFields() != 0 {
			return false // It returns variables.
		}
		c.exits[exit] = true
		return true
	case *ast.IncDecStmt:
		if c.inner([]ast.Expr{x.X}) {
			return true
		}
		o := c.outer(x.X)
		return o != nil && c.adds(o, "+") || c.writes(x)
	case *ast.ExprStmt:
		return c.writes(x)
	case *ast.AssignStmt:
		if x.Tok == token.DEFINE || c.inner(x.Lhs) {
			if x.Tok != token.DEFINE && x.Tok != token.ASSIGN && !totalOperator(token.Token(x.Tok+token.ADD-token.ADD_ASSIGN)) {
				return false
			}
			if a, ok := ast.Unparen(x.Rhs[0]).(*ast.TypeAssertExpr); ok && len(x.Lhs) == 2 && len(x.Rhs) == 1 {
				return c.total(a.X) // s, ok := v.(string)
			}
			return !slices.ContainsFunc(x.Lhs, func(e ast.Expr) bool { return !isIdent(e) }) && c.allTotal(x.Rhs)
		}
		o, what := c.change(x)
		if o == nil {
			return c.writes(x)
		}
		if x.Tok != token.ASSIGN {
			return c.total(x.Rhs[0]) && c.adds(o, what)
		}
		if what == "min" || what == "max" {
			c.reads[o]++
			return c.allTotal(ast.Unparen(x.Rhs[0]).(*ast.CallExpr).Args) && c.combines(o, what)
		}
		if old, ok := c.changes[o]; ok && old != what {
			return false
		}
		c.changes[o], c.loose = what, true
		return true
	}
	return false
}

// adds notes a change of a sum, or of what another operator combines. Whole
// numbers wrap around, so the order of the terms makes no difference.
func (c *orderCheck) adds(o types.Object, op string) bool {
	b, ok := o.Type().Underlying().(*types.Basic)
	return ok && b.Info()&types.IsInteger != 0 && c.combines(o, op)
}

// combines notes a change that has the same end in every order.
func (c *orderCheck) combines(o types.Object, op string) bool {
	if old, ok := c.changes[o]; ok && old != op {
		return false
	}
	c.changes[o], c.loose = op, true
	return true
}

// extreme recognizes if v < least { least = v }, where least is a variable from
// around the loop and v does not depend on it. Equal numbers or strings are the same,
// so it can also be <=. A floating-point number can be NaN.
func (c *orderCheck) extreme(x *ast.IfStmt) (types.Object, string) {
	if x.Init != nil && !c.stmt(x.Init) || x.Else != nil || len(x.Body.List) != 1 {
		return nil, ""
	}
	cond, ok := ast.Unparen(x.Cond).(*ast.BinaryExpr)
	set, assigns := x.Body.List[0].(*ast.AssignStmt)
	if !ok || !assigns || set.Tok != token.ASSIGN || len(set.Lhs) != 1 || len(set.Rhs) != 1 {
		return nil, ""
	}
	info := c.u.src.info
	o := c.outer(set.Lhs[0])
	v := set.Rhs[0]
	if o == nil || !ordersExactly(o.Type()) || !isPath(info, v) || usesVariable(info, v, o) || !c.total(v) {
		return nil, ""
	}
	less := cond.Op == token.LSS || cond.Op == token.LEQ
	if !less && cond.Op != token.GTR && cond.Op != token.GEQ {
		return nil, ""
	}
	switch {
	case samePath(info, cond.X, v) && samePath(info, cond.Y, set.Lhs[0]):
	case samePath(info, cond.Y, v) && samePath(info, cond.X, set.Lhs[0]):
		less = !less
	default:
		return nil, ""
	}
	if less {
		return o, "min"
	}
	return o, "max"
}

// ordersExactly reports whether two values of type t that are not less than one
// another are the same.
func ordersExactly(t types.Type) bool {
	b, ok := t.Underlying().(*types.Basic)
	return ok && b.Info()&(types.IsInteger|types.IsString) != 0
}

// change returns the variable from around the loop that x assigns to, and the
// constant that it gets.
func (c *orderCheck) change(x *ast.AssignStmt) (types.Object, string) {
	if len(x.Lhs) != 1 || len(x.Rhs) != 1 {
		return nil, ""
	}
	o := c.outer(x.Lhs[0])
	if o == nil {
		return nil, ""
	}
	v := c.u.src.info.Types[x.Rhs[0]].Value
	switch x.Tok {
	case token.ADD_ASSIGN, token.SUB_ASSIGN:
		return o, "+"
	case token.MUL_ASSIGN, token.AND_ASSIGN, token.OR_ASSIGN, token.XOR_ASSIGN:
		return o, x.Tok.String()
	case token.ASSIGN:
		if v != nil {
			return o, "=" + v.ExactString()
		}
		// least = min(least, v)
		if call, ok := ast.Unparen(x.Rhs[0]).(*ast.CallExpr); ok && ordersExactly(o.Type()) {
			name := builtinName(c.u.src.info, call)
			if (name == "min" || name == "max") && slices.ContainsFunc(call.Args, func(e ast.Expr) bool {
				id, ok := ast.Unparen(e).(*ast.Ident)
				return ok && c.u.src.info.Uses[id] == o
			}) {
				return o, name
			}
		}
	}
	return nil, ""
}

// outer returns the local variable from around the loop that e names, or nil.
func (c *orderCheck) outer(e ast.Expr) types.Object {
	id, ok := ast.Unparen(e).(*ast.Ident)
	if !ok {
		return nil
	}
	o, ok := c.u.src.info.Uses[id].(*types.Var)
	if !ok || within(c.loop, o.Pos()) || !c.plain(o) {
		return nil
	}
	return o
}

// inner reports whether list has only variables that each pass has anew.
func (c *orderCheck) inner(list []ast.Expr) bool {
	return !slices.ContainsFunc(list, func(e ast.Expr) bool {
		id, ok := e.(*ast.Ident)
		if !ok {
			return true
		}
		o := c.u.src.info.ObjectOf(id)
		return id.Name != "_" && (o == nil || !within(c.loop, o.Pos()))
	})
}

// plain reports whether only code that names o can read or change it.
func (c *orderCheck) plain(o *types.Var) bool {
	u := c.u
	return u.around(o) && !u.uses.shared[o] && !u.uses.captured[o] && u.refs[o] == nil && u.states[o].state == nil && u.known[o] == nil
}

// unread reports whether the loop reads none of the variables that it changes,
// other than to combine them with a value.
func (c *orderCheck) unread() bool {
	info := c.u.src.info
	named := map[types.Object]int{}
	ast.Inspect(c.loop, func(n ast.Node) bool {
		switch x := n.(type) {
		case *ast.Ident:
			if o := info.Uses[x]; o != nil {
				named[o]++
			}
		case *ast.AssignStmt:
			if len(x.Lhs) == 1 && x.Tok != token.DEFINE {
				if o := c.outer(x.Lhs[0]); o != nil {
					named[o]--
				}
			}
		case *ast.IncDecStmt:
			if o := c.outer(x.X); o != nil {
				named[o]--
			}
		}
		return true
	})
	for o := range c.changes {
		if named[o] != c.reads[o] {
			return false
		}
	}
	return c.settledWrites(named)
}

func (c *orderCheck) allTotal(list []ast.Expr) bool {
	return !slices.ContainsFunc(list, func(e ast.Expr) bool { return !c.total(e) })
}

func totalOperator(op token.Token) bool {
	switch op {
	case token.QUO, token.REM, token.SHL, token.SHR:
		return false // It can panic.
	}
	return true
}

// totalFunctions of package strings give a result for every input.
var totalFunctions = []string{
	"Compare", "Contains", "ContainsAny", "ContainsRune", "Count", "Cut", "CutPrefix", "CutSuffix", "EqualFold", "HasPrefix", "HasSuffix",
	"Index", "IndexByte", "IndexRune", "LastIndex", "LastIndexByte", "ToLower", "ToUpper", "Trim", "TrimLeft", "TrimPrefix", "TrimRight", "TrimSpace", "TrimSuffix",
}

// total reports whether e always has a value, without an effect, and without a
// panic other than those that c.panics notes.
func (c *orderCheck) total(e ast.Expr) bool {
	info := c.u.src.info
	if tv := info.Types[e]; tv.Value != nil || tv.IsNil() {
		return true
	}
	switch x := e.(type) {
	case *ast.Ident:
		o, ok := info.Uses[x].(*types.Var)
		return ok && (within(c.loop, o.Pos()) || c.plain(o))
	case *ast.ParenExpr:
		return c.total(x.X)
	case *ast.UnaryExpr:
		return x.Op != token.ARROW && x.Op != token.AND && c.total(x.X)
	case *ast.BinaryExpr:
		if !totalOperator(x.Op) {
			by := info.Types[x.Y].Value
			whole := by != nil && by.Kind() == constant.Int && constant.Sign(by) > 0
			return whole && c.total(x.X)
		}
		return !types.IsInterface(info.TypeOf(x.X)) && !types.IsInterface(info.TypeOf(x.Y)) && c.total(x.X) && c.total(x.Y)
	case *ast.SelectorExpr:
		sel := info.Selections[x]
		if sel == nil || sel.Kind() != types.FieldVal {
			return false
		}
		c.panics = c.panics || sel.Indirect()
		return c.total(x.X)
	case *ast.IndexExpr:
		m, ok := info.TypeOf(x.X).Underlying().(*types.Map)
		return ok && foundAgain(m.Key()) && c.total(x.X) && c.total(x.Index)
	case *ast.CompositeLit:
		if _, ok := info.TypeOf(x).Underlying().(*types.Struct); !ok {
			return false
		}
		return !slices.ContainsFunc(x.Elts, func(e ast.Expr) bool {
			if kv, ok := e.(*ast.KeyValueExpr); ok {
				e = kv.Value
			}
			return !c.total(e)
		})
	case *ast.CallExpr:
		if info.Types[x.Fun].IsType() {
			_, from := info.TypeOf(x.Args[0]).Underlying().(*types.Basic)
			_, to := info.TypeOf(x).Underlying().(*types.Basic)
			return from && to && c.total(x.Args[0])
		}
		if name := builtinName(info, x); name == "len" || name == "min" || name == "max" {
			return c.allTotal(x.Args)
		}
		f := staticFunction(info, callee(x))
		return f != nil && f.Pkg() != nil && f.Pkg().Path() == "strings" && f.Signature().Recv() == nil && slices.Contains(totalFunctions, f.Name()) && c.allTotal(x.Args)
	}
	return false
}
