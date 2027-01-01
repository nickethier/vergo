package core

import (
	"go/ast"
	"go/constant"
	"go/token"
	"go/types"
	"slices"
)

// Some function values work best where they are used. The copy then has the code
// of the function in place of the call:
//
//   - A loop over an iterator has the code of the iterator, with the body of the
//     loop in place of each call of yield. The result is an ordinary loop.
//   - A literal that writes to a map around it, as in add := func(k, v string) {
//     out[k] = v }, becomes part of the function that made the map. Vergo follows
//     writes only there.
//   - A function that returns a literal, together with a variable that changes
//     between its calls, leaves the variable in the function that uses it.
//
// Code that comes before the rest of a statement goes to copyUnit.pending. That
// keeps the order of Go only if nothing earlier in the statement has an effect or
// depends on one, see canHoist.

const (
	unknownYield  = "an iterator that calls yield in a way that Vergo does not follow. Vergo follows a call that ends the iterator if yield returns false, as in if !yield(x) { return }"
	keepsVariable = "a function that keeps a variable which changes between calls"
)

// inlineState is the part of a copyUnit for code that goes where a call was.
type inlineState struct {
	pending  []ast.Stmt                     // statements to run before the current one
	roots    []ast.Expr                     // what the current statement evaluates, see canHoist
	found    map[ast.Expr]*functionValue    // made by the statements in pending, see value
	lists    map[*ast.CallExpr]returnedList // see returned_lists.go
	hoisted  map[ast.Expr]bool              // calls whose code runs before the statement that they are in
	mixed    bool                           // The copy has code from other places in the source.
	hoisting ast.Expr                       // what canHoist is about

	inside    *copyUnit     // the unit whose code this is a part of, or nil
	code      *functionCode // what goes there
	direct    bool          // All literals of the unit go inline, so they share its variables.
	fluent    bool          // It returns its receiver, see chain.
	leave     *types.Label  // for a return statement, or nil if there can be none
	results   []*types.Var  // variables for the results
	oneStruct bool          // It returns a pointer to the variable hands, see runPointer.
	hands     *types.Var
	iterates  *loopBody // the loop, if the code is its iterator
	last      map[ast.Stmt]bool

	after  []ast.Stmt                           // what follows the code, see windowArgument
	names  map[types.Object]*listName           // parameters that are variables of the code around it, see changed_lists.go
	values map[types.Object]*types.TypeAndValue // parameters that are constants
	// pointees has the variables that pointer parameters always point to. The code
	// uses such a variable itself, so its address stays in the function.
	pointees map[types.Object]*types.Var
	targets  map[ast.Expr]*types.Var     // what calls that already ran point to, see made_pointers.go
	jumps    map[types.Object]loopLabels // for labels of loops over iterators
}

type loopLabels struct{ proceed, finish *types.Label }

// loopBody is the body of a loop over an iterator, which the iterator calls.
type loopBody struct {
	unit   *copyUnit // with the loop
	stmt   *ast.RangeStmt
	label  types.Object
	finish *types.Label
	exits  bool // The body can leave the loop.
	sites  int
}

// evaluated lists the expressions that s evaluates once, before anything else.
func evaluated(s ast.Stmt) []ast.Expr {
	switch x := s.(type) {
	case *ast.ExprStmt:
		return []ast.Expr{x.X}
	case *ast.ReturnStmt:
		return x.Results
	case *ast.IfStmt:
		return []ast.Expr{x.Cond}
	case *ast.RangeStmt:
		return []ast.Expr{x.X}
	case *ast.AssignStmt:
		if x.Tok != token.ASSIGN && x.Tok != token.DEFINE && !isIdent(x.Lhs[0]) {
			return nil // It also reads the left side.
		}
		var out []ast.Expr
		for _, e := range x.Lhs {
			if x.Tok != token.ASSIGN && x.Tok != token.DEFINE || !isIdent(e) {
				out = append(out, e)
			}
		}
		return append(out, x.Rhs...)
	case *ast.DeclStmt:
		if d := x.Decl.(*ast.GenDecl); len(d.Specs) == 1 {
			if v, ok := d.Specs[0].(*ast.ValueSpec); ok {
				return v.Values
			}
		}
	}
	return nil
}

// take returns the statements to run before the current one.
func (u *copyUnit) take() []ast.Stmt {
	out := u.pending
	u.pending = nil
	return out
}

// canHoist reports whether e can run before the rest of the current statement.
func (u *copyUnit) canHoist(e ast.Expr) bool {
	hoisting := u.hoisting
	defer func() { u.hoisting = hoisting }()
	u.hoisting = e
	found := false
	for _, root := range u.roots {
		ok := u.hoistable(root, e, &found)
		if !ok {
			return false
		}
	}
	return found
}

// hoistable reports whether nothing in x, other than e and what uses the result
// of e, can tell when e runs. It sets found if e is in x.
func (u *copyUnit) hoistable(x, e ast.Expr, found *bool) bool {
	if x == e {
		*found = true
		return true
	}
	if e.Pos() < x.Pos() || e.Pos() >= x.End() {
		return u.pure(x, *found)
	}
	all := func(list ...ast.Expr) bool {
		for _, a := range list {
			if a != nil && !u.hoistable(a, e, found) {
				return false
			}
		}
		return true
	}
	switch x := x.(type) {
	case *ast.ParenExpr:
		return all(x.X)
	case *ast.UnaryExpr:
		return x.Op != token.ARROW && all(x.X)
	case *ast.StarExpr:
		return all(x.X)
	case *ast.SelectorExpr:
		return all(x.X)
	case *ast.TypeAssertExpr:
		return all(x.X)
	case *ast.IndexExpr:
		return all(x.X, x.Index)
	case *ast.SliceExpr:
		return all(x.X, x.Low, x.High, x.Max)
	case *ast.CallExpr:
		return all(x.Fun) && all(x.Args...)
	case *ast.CompositeLit:
		return all(x.Elts...)
	case *ast.KeyValueExpr:
		if id, ok := x.Key.(*ast.Ident); ok {
			if o, ok := u.src.info.Uses[id].(*types.Var); ok && o.IsField() {
				return all(x.Value)
			}
		}
		return all(x.Key, x.Value)
	case *ast.BinaryExpr:
		if x.Op == token.LAND || x.Op == token.LOR {
			// The right side runs later, if at all.
			return all(x.X) && *found
		}
		return all(x.X, x.Y)
	}
	return false
}

// pure reports whether x has the same value, and no effect, before and after
// any call. If later is set, Go runs the calls in x after that call.
func (u *copyUnit) pure(x ast.Expr, later bool) bool {
	info := u.src.info
	if tv := info.Types[x]; tv.Value != nil || tv.IsType() || tv.IsNil() || u.hoisted[x] {
		return true
	}
	if u.steady(x, later) {
		return true
	}
	all := func(list ...ast.Expr) bool {
		return !slices.ContainsFunc(list, func(a ast.Expr) bool { return a != nil && !u.pure(a, later) })
	}
	switch x := x.(type) {
	case *ast.Ident:
		o, ok := info.ObjectOf(x).(*types.Var)
		if !ok {
			return true // a function, or _
		}
		if u.c.packageTable(u, o) != nil {
			return true
		}
		return u.around(o) && !u.uses.shared[o] && u.refs[o] == nil && (u.states[o].state == nil || u.c.more.lists && u.states[o].from == u.local)
	case *ast.FuncLit:
		return true
	case *ast.ParenExpr:
		return all(x.X)
	case *ast.UnaryExpr:
		return x.Op != token.ARROW && x.Op != token.AND && all(x.X)
	case *ast.BinaryExpr:
		switch x.Op {
		case token.QUO, token.REM, token.SHL, token.SHR:
			return false // It can panic.
		}
		if types.IsInterface(info.TypeOf(x.X)) || types.IsInterface(info.TypeOf(x.Y)) {
			return false
		}
		return all(x.X, x.Y)
	case *ast.SelectorExpr:
		sel := info.Selections[x]
		if sel == nil {
			v, isVar := info.Uses[x.Sel].(*types.Var)
			return !isVar || u.c.packageTable(u, v) != nil
		}
		return sel.Kind() == types.FieldVal && !sel.Indirect() && all(x.X)
	case *ast.CompositeLit:
		return all(x.Elts...)
	case *ast.KeyValueExpr:
		return all(x.Value) && (info.Types[x.Key].Type == nil || all(x.Key))
	case *ast.CallExpr:
		if u.returnedBy(x) != nil {
			return true // It has already run.
		}
		if u.c.lists && builtinName(info, x) == "append" && isFunctionList(info.TypeOf(x)) {
			return all(x.Args...) // Nothing sees the new list, or what it puts behind an old one.
		}
		if info.Types[x.Fun].IsType() {
			return convertsBasic(info, x) && all(x.Args...) && !(u.c.more.lists && u.readsList(x.Args[0]))
		}
		if u.c.more.lists && builtinName(info, x) == "len" && u.readsList(x.Args[0]) {
			return all(x.Args...) // A call changes only the elements.
		}
		if !all(x.Args...) {
			return false
		}
		f := staticFunction(info, callee(x))
		if f == nil {
			return false
		}
		if f.Signature().Recv() != nil {
			// Go copies a receiver that is not a pointer at a time that it does not say.
			fun, ok := ast.Unparen(x.Fun).(*ast.SelectorExpr)
			return ok && later && isPointerType(f.Signature().Recv().Type()) && u.pure(fun.X, later)
		}
		return later || u.onlyReturnsLiteral(f)
	}
	return false
}

// convertsBasic is false for the conversion of a slice to an array, which can panic.
func convertsBasic(info *types.Info, c *ast.CallExpr) bool {
	if _, basic := info.TypeOf(c).Underlying().(*types.Basic); basic {
		return true
	}
	return isFunctionType(info.TypeOf(c))
}

// onlyReturnsLiteral reports whether a call of f does nothing but make a function.
func (u *copyUnit) onlyReturnsLiteral(f *types.Func) bool {
	_, decl := u.c.table.declaration(f)
	if decl == nil || len(decl.Body.List) != 1 {
		return false
	}
	r, ok := decl.Body.List[0].(*ast.ReturnStmt)
	if !ok || len(r.Results) != 1 {
		return false
	}
	_, ok = ast.Unparen(r.Results[0]).(*ast.FuncLit)
	return ok
}

// mustInline reports whether Vergo can follow the call e of v only inline.
func (u *copyUnit) mustInline(v *functionValue, e *ast.CallExpr) bool {
	if v.code == nil || v.code.loop != nil || v.code.record != nil {
		return false
	}
	if v.object != nil || u.writesOutside(v) || u.direct && u.c.shares && v.code.lit != nil && v.code.unit.uses != nil && slices.ContainsFunc(v.code.free, func(f freeVar) bool { return v.code.unit.uses.changed[f.from] }) {
		return true
	}
	if v.code.decl == nil {
		return false
	}
	if u.c.more.flat && u.lendsLocal(v, e) || u.c.more.lists && u.changesList(v) {
		return true
	}
	found := false
	for _, a := range e.Args {
		found = u.passesWriter(a) || found
	}
	return found
}

// passesWriter reports whether the argument a is a function that writesOutside.
func (u *copyUnit) passesWriter(a ast.Expr) bool {
	switch a := ast.Unparen(a).(type) {
	case *ast.FuncLit:
		return u.passesOn(u.literal(a, false))
	case *ast.Ident:
		if known := u.holds(a); known != nil {
			return slices.ContainsFunc(known.elements, func(v *functionValue) bool { return v.code != nil && u.passesOn(v) })
		}
	case *ast.CallExpr:
		if !isFunctionType(u.src.info.TypeOf(a)) {
			return false
		}
		v := u.value(a, false)
		if v == nil {
			return false
		}
		if u.found == nil {
			u.found = map[ast.Expr]*functionValue{}
		}
		u.found[a] = v
		return v.code != nil && u.passesOn(v)
	}
	return false
}

// passesOn reports whether a function that gets v goes inline. With more.flat, it
// is enough that v keeps the address of a variable.
func (u *copyUnit) passesOn(v *functionValue) bool {
	return u.writesOutside(v) || u.c.more.flat && v.keepsAddress()
}

func (v *functionValue) keepsAddress() bool {
	return slices.ContainsFunc(v.captures, func(c capture) bool { return c.pointee() != nil && c.part == nil })
}

// splitIf writes "if a && f(g) { … }" as two statements if g is a function. The
// code of f can then go before the second one, see canHoist.
func (u *copyUnit) splitIf(s ast.Stmt) ([]ast.Stmt, bool) {
	x, ok := s.(*ast.IfStmt)
	if !ok || !u.c.more.flat || x.Else != nil {
		return nil, false
	}
	both, ok := ast.Unparen(x.Cond).(*ast.BinaryExpr)
	if !ok || both.Op != token.LAND {
		return nil, false
	}
	info, passes := u.src.info, false
	ast.Inspect(both.Y, func(n ast.Node) bool {
		if c, ok := n.(*ast.CallExpr); ok && !info.Types[c.Fun].IsType() {
			f := staticFunction(info, callee(c))
			passes = passes || f != nil && takesFunctions(f.Signature())
		}
		return !passes
	})
	if !passes {
		return nil, false
	}
	inner := &ast.IfStmt{If: x.If, Cond: both.Y, Body: x.Body}
	return u.stmt(&ast.IfStmt{If: x.If, Init: x.Init, Cond: both.X, Body: &ast.BlockStmt{Lbrace: x.Body.Lbrace, List: []ast.Stmt{inner}, Rbrace: x.Body.Rbrace}}), true
}

func (u *copyUnit) anyWritesOutside(known *functionVar) bool {
	return slices.ContainsFunc(known.elements, func(v *functionValue) bool { return v.code != nil && u.writesOutside(v) })
}

// writesOutside reports whether the code changes something from outside in a way
// that Vergo follows only in the function that made it: it writes to a map or to
// two structs, or it is the body of a loop over an iterator.
func (u *copyUnit) writesOutside(v *functionValue) bool {
	code := v.code
	if code.loop != nil {
		return true
	}
	if code.record != nil {
		return slices.ContainsFunc(code.record, func(f recordField) bool {
			known, _ := v.field(f.field.Name())
			return known != nil && u.anyWritesOutside(known)
		})
	}
	if code.lit == nil && !code.parts && (code.decl == nil || !takesFunctions(code.sig)) {
		return false
	}
	if slices.ContainsFunc(code.free, func(f freeVar) bool { return f.known != nil && u.anyWritesOutside(f.known) }) {
		return true
	}
	// Vergo follows one struct that a function changes for its caller. The
	// variables that a literal changes are in such a struct.
	if code.lit != nil {
		structs := map[*types.Var]bool{}
		for _, c := range v.captures {
			if structPointer(c.typ) != nil {
				structs[c.from] = true
			}
		}
		n := len(structs)
		for _, t := range tupleTypes(code.sig.Params()) {
			if structPointer(t) != nil {
				n++
			}
		}
		if n > 1 && code.sharesState() {
			return true
		}
	}
	body := code.decl.Body
	if code.lit != nil {
		body = code.lit.Body
	}
	subst := code.subst
	if code.lit != nil {
		subst = code.unit.subst
	}
	info, found := code.src.info, false
	written := func(e ast.Expr) {
		id, ok := ast.Unparen(e).(*ast.Ident)
		if !ok {
			return
		}
		if t := substitute(info.TypeOf(id), subst); t == nil || !isMapType(t) {
			return
		}
		o := info.Uses[id]
		found = found || o != nil && !within(body, o.Pos())
	}
	element := func(e ast.Expr) {
		if x, ok := ast.Unparen(e).(*ast.IndexExpr); ok {
			written(x.X)
		}
	}
	ast.Inspect(body, func(n ast.Node) bool {
		switch x := n.(type) {
		case *ast.AssignStmt:
			for _, e := range x.Lhs {
				element(e)
			}
		case *ast.IncDecStmt:
			element(x.X)
		case *ast.CallExpr:
			if name := builtinName(info, x); name == "delete" || name == "clear" {
				written(x.Args[0])
			} else if c, name := libraryCall(info, x); name == "maps.Copy" {
				written(c.Args[0])
			}
		}
		return !found
	})
	return found
}

// sharesState reports whether a literal, or one that it keeps, uses variables
// that a literal changes.
func (code *functionCode) sharesState() bool {
	return slices.ContainsFunc(code.free, func(f freeVar) bool {
		return f.state != nil || f.known != nil && slices.ContainsFunc(f.known.elements, func(v *functionValue) bool { return v.code != nil && v.code.sharesState() })
	})
}

// inlineCall returns the result of the call e of v, whose code runs before the
// current statement.
func (u *copyUnit) inlineCall(v *functionValue, e *ast.CallExpr) ast.Expr {
	if v.code.sig.Results().Len() != 1 || !u.canHoist(e) {
		return u.call(v, e)
	}
	out, results := u.expand(v, e, nil)
	u.pending = append(u.pending, out...)
	if u.c.more.lists {
		u.hoist(e)
	}
	return u.c.use(results[0], e.Pos())
}

// inlined copies a statement that calls a function which goes inline.
func (u *copyUnit) inlined(s ast.Stmt) ([]ast.Stmt, bool) {
	switch x := s.(type) {
	case *ast.IfStmt:
		if u.callsYield(x.Cond) {
			return u.yieldIf(x), true
		}
	case *ast.ExprStmt:
		call, ok := ast.Unparen(x.X).(*ast.CallExpr)
		if !ok {
			return nil, false
		}
		if loop := u.yields(call); loop != nil {
			return u.site(loop, call, u.last[s]), true
		}
		if out, n := u.copyCall(call); n != nil {
			return out, true
		}
		if v := u.inlineValue(call); v != nil {
			out, _ := u.expand(v, call, nil)
			return out, true
		}
	case *ast.AssignStmt:
		if len(x.Lhs) < 2 || len(x.Rhs) != 1 {
			return nil, false
		}
		call, ok := ast.Unparen(x.Rhs[0]).(*ast.CallExpr)
		if !ok {
			return nil, false
		}
		if v := u.inlineValue(call); v != nil && u.canHoist(call) {
			out, results := u.expand(v, call, nil)
			one := *x
			one.Rhs = nil
			n := u.generic(&one).(*ast.AssignStmt)
			for _, r := range results {
				n.Rhs = append(n.Rhs, u.c.use(r, x.Pos()))
			}
			return append(out, n), true
		}
	}
	return nil, false
}

// inlineValue returns the function that the statement s calls, if it goes inline.
func (u *copyUnit) inlineValue(call *ast.CallExpr) *functionValue {
	info := u.src.info
	if info.Types[call.Fun].IsType() || info.Types[call.Fun].IsBuiltin() {
		return nil
	}
	switch ast.Unparen(call.Fun).(type) {
	case *ast.Ident, *ast.FuncLit, *ast.SelectorExpr, *ast.IndexExpr, *ast.IndexListExpr:
	default:
		return nil
	}
	pending := len(u.pending)
	if v := u.value(call.Fun, false); v != nil && u.mustInline(v, call) {
		return v
	}
	u.pending, u.found = u.pending[:pending], nil
	return nil
}

// expand returns the code of v for the call e, and the variables with its
// results. The call is made from code of u.
func (u *copyUnit) expand(v *functionValue, e *ast.CallExpr, loop *loopBody) ([]ast.Stmt, []*types.Var) {
	if _, name := libraryCall(u.src.info, e); name == "maps.DeleteFunc" {
		u.fail(e.Pos(), name+", which changes a map in a loop over it")
	}
	code := v.code
	if code.decl == nil {
		u.fail(e.Pos(), "a function without Go source whose code has to go where the call is: "+code.name)
	}
	// A method can keep a function from its arguments in the struct.
	n, out := u.enter(v, e, v.object != nil)
	n.iterates = loop
	_, body := n.source()
	if loop != nil {
		n.last = lastStatements(body)
	}
	names := parameterNames(code)
	declare := func(v *types.Var) {
		spec := &ast.ValueSpec{Names: []*ast.Ident{u.c.definition(v)}, Type: &ast.Ident{NamePos: e.Pos(), Name: "_"}}
		out = append(out, &ast.DeclStmt{Decl: &ast.GenDecl{TokPos: e.Pos(), Tok: token.VAR, Specs: []ast.Spec{spec}}})
	}
	n.fluent = v.object != nil && code.fn != nil && u.c.table.isFluent(code.fn)
	for i := range code.sig.Results().Len() {
		if n.fluent {
			break // The code around the call has the struct.
		}
		r := code.sig.Results().At(i)
		if holdsFunctions(r.Type()) {
			u.failBecause(e.Pos(), unfollowedResult, errReturnedList)
		}
		var v *types.Var
		if id := names.results[i]; id != nil && id.Name != "_" {
			o := code.src.info.Defs[id].(*types.Var)
			if n.states[o].state != nil {
				u.fail(id.Pos(), "a function literal changes "+o.Name()+", which is a result")
			}
			v = n.variable(o)
		} else {
			v = types.NewVar(e.Pos(), n.pkg.pkg, "result", r.Type())
			n.owned[v] = true
		}
		n.results = append(n.results, v)
		declare(v)
	}
	n.leave = types.NewLabel(e.Pos(), n.pkg.pkg, "leave")
	if loop != nil {
		n.leave = loop.finish
	}
	done := n.whole(body)
	if len(n.gives) != 0 {
		u.fail(e.Pos(), "a strings.Builder passed to code that has to go where the call is")
	}
	return append(append(out, u.c.once(done.List, n.leave, e)), n.after...), n.results
}

// enter returns a unit for the code of v that is a part of u, and the statement
// that sets its parameters.
func (u *copyUnit) enter(v *functionValue, e *ast.CallExpr, held bool) (*copyUnit, []ast.Stmt) {
	code := v.code
	for p := u; p != nil; p = p.inside {
		if p.code != nil && (p.code == code || code.lit != nil && p.code.lit == code.lit && p.code.unit == code.unit) {
			u.fail(e.Pos(), "code that calls itself, and has to go where the call is")
		}
	}
	if u.c.count++; u.c.count > maxFunctionCopies {
		u.fail(e.Pos(), "too many copies of functions that take functions")
	}
	host := u
	for ; host != nil; host = host.inside {
		host.mixed = true
	}
	bound := u.slotsFor(v, e, held, true)
	n := u.c.unitFor(code)
	n.inside, n.code, n.direct = u, code, u.direct
	for _, s := range bound.slots {
		if s.list != nil {
			if n.names == nil {
				n.names = map[types.Object]*listName{}
			}
			n.names[s.from] = s.list
		}
	}
	n.start()
	uses := code.src.variableUses(code.decl)
	pos := e.Pos()
	set := &ast.AssignStmt{TokPos: pos, Tok: token.DEFINE}
	named := false
	var out []ast.Stmt
	bind := func(s slot, x ast.Expr) {
		p := types.NewVar(n.node.Pos(), n.pkg.pkg, s.name, s.typ)
		n.owned[p] = true
		s.set(n, p)
		if s.name == "_" {
			set.Lhs = append(set.Lhs, &ast.Ident{NamePos: pos, Name: "_"})
		} else {
			set.Lhs = append(set.Lhs, u.c.definition(p))
			named = true
		}
		set.Rhs = append(set.Rhs, x)
	}
	for _, s := range bound.slots {
		if s.window != nil {
			before, own, after := u.ownPart(s.window)
			out = append(append(out, s.window.before...), before)
			bind(s, own.make())
			n.after = append(n.after, after...)
			continue
		}
		if s.expr == nil {
			// Go makes a slice for the last arguments.
			if e.Ellipsis.IsValid() {
				bind(s, bound.tail[0])
				continue
			}
			var list ast.Expr
			if len(bound.tail) == 0 {
				list = u.c.null(s.typ, pos)
			} else {
				list = &ast.CompositeLit{Lbrace: e.Lparen, Elts: bound.tail, Rbrace: e.Rparen}
				u.c.info.Types[list] = types.TypeAndValue{Type: s.typ}
			}
			bind(s, list)
			continue
		}
		if s.list != nil {
			n.rename(s.from, s.list)
			if s.list.path != nil && s.list.follows {
				// Go reads the field now, and that can panic.
				out = append(out, &ast.AssignStmt{Lhs: []ast.Expr{&ast.Ident{NamePos: pos, Name: "_"}}, TokPos: pos, Tok: token.ASSIGN, Rhs: []ast.Expr{s.list.path(pos)}})
			}
			continue
		}
		once := s.from != nil && uses.assigned[s.from] == 1 && !uses.shared[s.from]
		if p, ok := s.from.(*types.Var); ok && !once && u.c.more.chains {
			once = u.c.table.samePointer(code.src, code.decl, p)
		}
		if once && s.points != nil {
			n.pointees[s.from] = s.points
			continue
		}
		x := s.expr()
		if tv := u.c.info.Types[x]; tv.Value != nil && once {
			n.values[s.from] = &types.TypeAndValue{Type: s.typ, Value: tv.Value}
			continue
		}
		if lit := newLiteral(x); lit != nil && once && u.c.more.chains && plainPointer(s.typ) {
			own := n.own(types.NewVar(n.node.Pos(), n.pkg.pkg, s.name, derefType(s.typ)))
			n.pointees[s.from] = own
			set.Lhs, set.Rhs = append(set.Lhs, u.c.definition(own)), append(set.Rhs, lit)
			named = true
			continue
		}
		bind(s, x)
	}
	for _, f := range bound.setups {
		f(n)
	}
	if !named {
		set.Tok = token.ASSIGN
	}
	if len(set.Lhs) != 0 {
		out = append(out, set)
	}
	return n, out
}

// expandMade puts the code of a function that returns a function before the
// current statement, and returns the result.
func (u *copyUnit) expandMade(target *functionValue, e *ast.CallExpr, held bool) *functionValue {
	n, out := u.enter(target, e, held)
	_, body := n.source()
	last, ok := body.List[len(body.List)-1].(*ast.ReturnStmt)
	if !ok || len(last.Results) != 1 {
		u.fail(e.Pos(), "a call of a function that does not end by returning one function")
	}
	before := n.whole(&ast.BlockStmt{Lbrace: body.Lbrace, List: body.List[:len(body.List)-1], Rbrace: body.Rbrace})
	n.roots = last.Results
	v := n.mustValue(last.Results[0], !n.direct || held)
	if len(n.gives) != 0 {
		u.fail(e.Pos(), "a strings.Builder passed to a function that returns a function")
	}
	kept, more := n.keep(&functionVar{elements: []*functionValue{v}}, last.Pos())
	u.pending = slices.Concat(u.pending, out, before.List, n.take(), more)
	return kept.elements[0]
}

// leaveWith copies a return statement of code that is inline.
func (u *copyUnit) leaveWith(x *ast.ReturnStmt) []ast.Stmt {
	if u.leave == nil {
		u.fail(x.Pos(), "a function that returns a function in more than one place")
	}
	if u.maybe != 0 {
		u.left = true
	}
	if u.oneStruct {
		p := u.pointsTo(x.Results[0])
		if p == nil || u.hands != nil && p != u.hands {
			u.fail(x.Pos(), "a function that returns a pointer that Vergo does not follow")
		}
		u.hands = p
	}
	var out []ast.Stmt
	if len(x.Results) != 0 && !u.fluent && !u.oneStruct {
		set := &ast.AssignStmt{TokPos: x.Pos(), Tok: token.ASSIGN}
		for _, r := range u.results {
			set.Lhs = append(set.Lhs, u.c.use(r, x.Pos()))
		}
		for _, e := range x.Results {
			set.Rhs = append(set.Rhs, u.expr(e))
		}
		out = append(u.take(), set)
	}
	return append(out, &ast.BranchStmt{TokPos: x.Pos(), Tok: token.BREAK, Label: u.c.use(u.leave, x.Pos())})
}

// isMapLoop reports whether x loops over an iterator that mapRange handles, if
// the copy is generic.
func (u *copyUnit) isMapLoop(x *ast.RangeStmt) bool {
	c, name := libraryCall(u.src.info, x.X)
	return !u.c.generic && c != nil && len(c.Args) == 1 && slices.Contains([]string{"maps.Keys", "maps.All", "maps.Values", "slices.All", "slices.Values"}, name)
}

// eachYield copies a loop over an iterator.
func (u *copyUnit) eachYield(x *ast.RangeStmt, label types.Object) ast.Stmt {
	info := u.src.info
	u.roots = []ast.Expr{x.X}
	direct := u.direct
	u.direct = true
	v := func() *functionValue { defer func() { u.direct = direct }(); return u.value(x.X, false) }()
	if v == nil {
		u.fail(x.X.Pos(), "a loop over an iterator that Vergo does not know")
	}
	if v.code == nil {
		u.fail(x.X.Pos(), "a loop over a nil iterator")
	}
	before := u.take()
	for _, e := range []ast.Expr{x.Key, x.Value} {
		if e != nil && !isIdent(e) {
			u.fail(e.Pos(), "a loop over an iterator that assigns to something other than a variable")
		}
	}
	loop := &loopBody{unit: u, stmt: x, label: label, finish: types.NewLabel(x.Pos(), u.pkg.pkg, "finish"), exits: leavesBody(info, x.Body, label)}
	params := v.code.sig.Params()
	if params.Len() != 1 || !isFunctionType(params.At(0).Type()) {
		u.fail(x.X.Pos(), "a loop over an iterator that Vergo does not know")
	}
	yield := &ast.Ident{NamePos: x.X.Pos(), Name: "yield"}
	old := u.comparisons
	u.comparisons = map[ast.Expr]*functionValue{yield: {code: &functionCode{name: "yield", loop: loop, sig: params.At(0).Type().Underlying().(*types.Signature)}}}
	defer func() { u.comparisons = old }()
	call := &ast.CallExpr{Fun: x.X, Lparen: x.X.End(), Args: []ast.Expr{yield}, Rparen: x.End() - 1}
	out, _ := u.expand(v, call, loop)
	return &ast.BlockStmt{Lbrace: x.Pos(), List: append(before, out...), Rbrace: x.End()}
}

// leavesBody reports whether code in the body of a loop can end the loop.
func leavesBody(info *types.Info, body *ast.BlockStmt, label types.Object) bool {
	found := false
	inside := map[types.Object]bool{}
	ast.Inspect(body, func(n ast.Node) bool {
		switch x := n.(type) {
		case *ast.FuncLit:
			return false
		case *ast.LabeledStmt:
			inside[info.Defs[x.Label]] = true
		}
		return true
	})
	var visit func(root ast.Node, other bool)
	visit = func(root ast.Node, other bool) {
		ast.Inspect(root, func(n ast.Node) bool {
			if n == root {
				return true
			}
			switch x := n.(type) {
			case *ast.FuncLit:
				return false
			case *ast.ForStmt, *ast.RangeStmt, *ast.SwitchStmt, *ast.TypeSwitchStmt, *ast.SelectStmt:
				visit(n, true)
				return false
			case *ast.ReturnStmt:
				found = true
			case *ast.BranchStmt:
				if x.Label != nil {
					to := info.Uses[x.Label]
					found = found || !inside[to] && !(to == label && x.Tok == token.CONTINUE)
				} else {
					found = found || x.Tok == token.BREAK && !other
				}
			}
			return true
		})
	}
	visit(body, false)
	return found
}

// lastStatements finds the statements after which the function returns without
// doing anything else.
func lastStatements(body *ast.BlockStmt) map[ast.Stmt]bool {
	out := map[ast.Stmt]bool{}
	var end func(ast.Stmt)
	list := func(list []ast.Stmt) {
		if len(list) != 0 {
			end(list[len(list)-1])
		}
	}
	end = func(s ast.Stmt) {
		out[s] = true
		switch x := s.(type) {
		case *ast.BlockStmt:
			list(x.List)
		case *ast.IfStmt:
			list(x.Body.List)
			if x.Else != nil {
				end(x.Else)
			}
		}
	}
	list(body.List)
	ast.Inspect(body, func(n ast.Node) bool {
		if _, ok := n.(*ast.FuncLit); ok {
			return false
		}
		var stmts []ast.Stmt
		switch x := n.(type) {
		case *ast.BlockStmt:
			stmts = x.List
		case *ast.CaseClause:
			stmts = x.Body
		}
		for i := range len(stmts) - 1 {
			if bareReturn(stmts[i+1]) {
				end(stmts[i])
			}
		}
		return true
	})
	return out
}

func bareReturn(s ast.Stmt) bool {
	r, ok := s.(*ast.ReturnStmt)
	return ok && len(r.Results) == 0
}

// yields returns the loop whose body the call runs, or nil.
func (u *copyUnit) yields(c *ast.CallExpr) *loopBody {
	id, ok := ast.Unparen(c.Fun).(*ast.Ident)
	if !ok {
		return nil
	}
	known := u.known[u.src.info.Uses[id]]
	if known == nil || known.list || known.elements[0].code == nil {
		return nil
	}
	return known.elements[0].code.loop
}

func (u *copyUnit) callsYield(e ast.Expr) bool {
	found := false
	ast.Inspect(e, func(n ast.Node) bool {
		if c, ok := n.(*ast.CallExpr); ok && u.yields(c) != nil {
			found = true
		}
		_, lit := n.(*ast.FuncLit)
		return !found && !lit
	})
	return found
}

// yieldIf copies a statement such as if !yield(x) { return }.
func (u *copyUnit) yieldIf(x *ast.IfStmt) []ast.Stmt {
	if x.Init != nil || x.Else != nil || len(x.Body.List) != 1 {
		u.fail(x.Pos(), unknownYield)
	}
	leave, ok := x.Body.List[0].(*ast.ReturnStmt)
	if !ok {
		u.fail(x.Pos(), unknownYield)
	}
	// The body of the loop runs in place of the call. If it leaves the loop, then
	// yield returns false, and the iterator returns.
	var when func(e ast.Expr, yes bool) []ast.Stmt // leaves if e has the value yes
	when = func(e ast.Expr, yes bool) []ast.Stmt {
		if !u.callsYield(e) {
			u.roots = []ast.Expr{e}
			cond := u.expr(e)
			if !yes {
				cond = u.c.unary(token.NOT, cond, types.Typ[types.Bool], e.Pos())
			}
			before := u.take()
			var body []ast.Stmt
			u.perhaps(func() { body = u.stmt(leave) })
			return append(before, &ast.IfStmt{If: x.If, Cond: cond, Body: &ast.BlockStmt{Lbrace: x.Body.Lbrace, List: body, Rbrace: x.Body.Rbrace}})
		}
		switch e := ast.Unparen(e).(type) {
		case *ast.UnaryExpr:
			if e.Op == token.NOT {
				return when(e.X, !yes)
			}
		case *ast.CallExpr:
			if loop := u.yields(e); loop != nil && !yes {
				return u.site(loop, e, bareReturn(leave))
			}
		case *ast.BinaryExpr:
			if e.Op == token.LOR && yes || e.Op == token.LAND && !yes {
				return append(when(e.X, yes), when(e.Y, yes)...)
			}
			if (e.Op == token.LAND || e.Op == token.LOR) && !u.callsYield(e.X) {
				u.roots = []ast.Expr{e.X}
				cond := u.expr(e.X)
				if !yes {
					cond = u.c.unary(token.NOT, cond, types.Typ[types.Bool], e.Pos())
				}
				before := u.take()
				var body []ast.Stmt
				u.perhaps(func() { body = when(e.Y, yes) })
				return append(before, &ast.IfStmt{If: x.If, Cond: cond, Body: &ast.BlockStmt{Lbrace: x.Body.Lbrace, List: body, Rbrace: x.Body.Rbrace}})
			}
		}
		u.fail(e.Pos(), unknownYield)
		return nil
	}
	return when(x.Cond, true)
}

// site returns the body of the loop for one call of yield. If ends is set, the
// function around the call returns if yield returns false.
func (u *copyUnit) site(loop *loopBody, call *ast.CallExpr, ends bool) []ast.Stmt {
	if loop.exits && !(ends && u.iterates == loop) {
		u.fail(call.Pos(), unknownYield)
	}
	if loop.sites++; loop.sites > maxListLoop {
		u.fail(call.Pos(), "an iterator that calls yield in too many places")
	}
	u.roots = call.Args
	var args []ast.Expr
	for _, a := range call.Args {
		args = append(args, u.expr(a))
	}
	out := u.take()

	o, x := loop.unit, loop.stmt
	proceed, finish, direct, comparisons := o.proceed, o.finish, o.direct, o.comparisons
	o.maybe++
	o.repeats++
	o.c.passes++
	defer func() {
		o.repeats--
		o.proceed, o.finish, o.direct, o.comparisons = proceed, finish, direct, comparisons
		o.maybe--
	}()
	o.comparisons = nil
	next := types.NewLabel(x.Pos(), o.pkg.pkg, "proceed")
	o.proceed, o.finish = next, loop.finish
	if loop.label != nil {
		o.jumps[loop.label] = loopLabels{next, loop.finish}
	}
	// Each pass has its own variables and labels.
	own := func(v types.Object) bool { return within(x, v.Pos()) && !within(x.X, v.Pos()) }
	for v := range o.vars {
		if own(v) {
			delete(o.vars, v)
		}
	}
	for v := range o.labels {
		if own(v) {
			delete(o.labels, v)
		}
	}
	if loop.sites > 1 {
		o.outlives(x.Body)
	}
	if len(args) != 0 {
		set := &ast.AssignStmt{TokPos: x.TokPos, Tok: token.ASSIGN, Rhs: args}
		vars := []ast.Expr{x.Key, x.Value}
		sig := o.src.info.TypeOf(x.X).Underlying().(*types.Signature).Params().At(0).Type().Underlying().(*types.Signature)
		for i := range sig.Params().Len() {
			var to ast.Expr = &ast.Ident{NamePos: x.Pos(), Name: "_"}
			if id, ok := vars[i].(*ast.Ident); ok && id.Name != "_" {
				if to = o.expr(id); x.Tok == token.DEFINE {
					set.Tok = token.DEFINE
				}
			}
			set.Lhs = append(set.Lhs, to)
		}
		out = append(out, set)
	}
	body := o.body(x.Body)
	if !jumpsOut(o.src.info, x.Body, loop.label) {
		return append(out, body)
	}
	return append(out, u.c.once([]ast.Stmt{body}, next, x))
}

// jumpsOut reports whether the body of a loop has a continue for this loop.
func jumpsOut(info *types.Info, body *ast.BlockStmt, label types.Object) bool {
	found := leavesLoop(body)
	ast.Inspect(body, func(n ast.Node) bool {
		if b, ok := n.(*ast.BranchStmt); ok && b.Label != nil && label != nil {
			found = found || info.Uses[b.Label] == label
		}
		return !found
	})
	return found
}

// constantValue returns the value of an expression that the copy knows, or nil.
func (u *copyUnit) constantValue(e ast.Expr) constant.Value {
	e = ast.Unparen(e)
	if v := u.src.info.Types[e].Value; v != nil {
		return v
	}
	switch x := e.(type) {
	case *ast.Ident:
		if v := u.values[u.src.info.Uses[x]]; v != nil {
			return v.Value
		}
	case *ast.CallExpr:
		return u.constantLength(x)
	}
	return nil
}

// constantLength returns the length of a text that the copy knows, or nil.
func (u *copyUnit) constantLength(x *ast.CallExpr) constant.Value {
	if len(u.values) == 0 || len(x.Args) != 1 || builtinName(u.src.info, x) != "len" {
		return nil
	}
	if v := u.constantValue(x.Args[0]); v != nil && v.Kind() == constant.String {
		return constant.MakeInt64(int64(len(constant.StringVal(v))))
	}
	return nil
}

// constantBool returns the value of a condition that the copy knows, or nil.
func (u *copyUnit) constantBool(e ast.Expr) constant.Value {
	if x, ok := ast.Unparen(e).(*ast.BinaryExpr); ok && compares(x.Op) {
		a, b := u.constantValue(x.X), u.constantValue(x.Y)
		if a == nil || b == nil || a.Kind() != b.Kind() || a.Kind() != constant.Int && a.Kind() != constant.String && a.Kind() != constant.Bool {
			return nil
		}
		return constant.MakeBool(constant.Compare(a, x.Op, b))
	}
	if v := u.constantValue(e); v != nil && v.Kind() == constant.Bool {
		return v
	}
	return nil
}

// pointeeField copies p.f as x.f if p always points to the variable x.
func (u *copyUnit) pointeeField(e *ast.SelectorExpr) ast.Expr {
	id, ok := ast.Unparen(e.X).(*ast.Ident)
	if u.c.more.chains {
		if x := u.pointsTo(e.X); x != nil {
			return u.fieldOfMade(x, e)
		}
	}
	if !ok || u.pointees[u.src.info.Uses[id]] == nil {
		return nil
	}
	x, sel := u.pointees[u.src.info.Uses[id]], u.src.info.Selections[e]
	if sel == nil || sel.Kind() != types.FieldVal || len(sel.Index()) != 1 || len(u.subst) != 0 {
		return nil
	}
	n := &ast.SelectorExpr{X: u.c.use(x, id.Pos()), Sel: u.c.use(sel.Obj(), e.Sel.Pos())}
	u.retype(e, n)
	u.c.info.Selections[n] = u.c.chooseField(x.Type(), sel.Obj().(*types.Var))
	return n
}

// mark notes on a copy that it has code from several places in the source.
func (u *copyUnit) mark(decl *ast.FuncDecl) {
	if u.mixed {
		decl.Doc = mixedSource
	}
}

var mixedSource = &ast.CommentGroup{List: []*ast.Comment{{Text: "// code from several places"}}}

func isMixed(syntax ast.Node) bool {
	decl, ok := syntax.(*ast.FuncDecl)
	return ok && decl.Doc == mixedSource
}

// mixedAt is syntaxAt for a copy with code from several places. A node there
// can hold code from outside its own positions, so it looks at every node, and
// takes the smallest with pos. Of equal ones, which are two copies of the same
// code, it takes the last. The path has every node around that one.
func mixedAt(syntax ast.Node, pos token.Pos) []ast.Node {
	var stack, best []ast.Node
	size := token.Pos(0)
	ast.Inspect(syntax, func(n ast.Node) bool {
		if n == nil {
			stack = stack[:len(stack)-1]
			return false
		}
		if _, doc := n.(*ast.CommentGroup); doc {
			return false
		}
		stack = append(stack, n)
		from, to := n.Pos(), n.End()
		if pos < from || pos >= to {
			return true
		}
		switch n.(type) {
		case *ast.Ident, *ast.BasicLit:
			if pos != from {
				return true // A name in a copy can be longer than in the source.
			}
		}
		if best == nil || to-from <= size {
			best, size = slices.Clone(stack), to-from
		}
		return true
	})
	return best
}
