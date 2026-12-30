package core

import (
	"go/ast"
	"go/token"
	"go/types"
	"slices"
)

// Calls often pass on a pointer that a function just made:
//
//	r := new(Msg).SetReply(req)
//	q := NewQuery("users").Where("age").Limit(10)
//
// Here every step has the same struct. The copy declares a variable for it, runs
// the code of each step before the statement, and uses the variable wherever the
// source uses the result, see own_pointers.go and inline.go:
//
//	var msg Msg
//	… // the code of SetReply, with msg and req
//
// This is right only if a call always returns the same pointer. The method has to
// return its receiver, one parameter, or one local variable on every path. With a
// single return statement it can also be a new struct.

// returnedPointer says which pointer a function returns.
type returnedPointer struct {
	known bool
	from  *types.Var // its receiver or parameter, or nil for a new struct
}

// returnsPointer finds the pointer that f returns.
func (t *sourceTable) returnsPointer(f *types.Func) returnedPointer {
	if known, ok := t.returned[f]; ok {
		return known
	}
	if t.returned == nil {
		t.returned = map[*types.Func]returnedPointer{}
	}
	t.returned[f] = returnedPointer{} // for a function that calls itself
	sig := f.Signature()
	if sig.Results().Len() != 1 || !plainPointer(sig.Results().At(0).Type()) || sig.Variadic() && takesFunctions(sig) || len(typeParameters(f)) != 0 {
		return returnedPointer{}
	}
	src, decl := t.declaration(f)
	if decl == nil || len(decl.Body.List) == 0 {
		return returnedPointer{}
	}
	if _, ok := decl.Body.List[len(decl.Body.List)-1].(*ast.ReturnStmt); !ok {
		return returnedPointer{}
	}
	out, first := returnedPointer{known: true}, true
	ast.Inspect(decl.Body, func(n ast.Node) bool {
		switch x := n.(type) {
		case *ast.FuncLit:
			return false
		case *ast.DeferStmt:
			out.known = false // It runs after the result is known.
		case *ast.ReturnStmt:
			if len(x.Results) != 1 {
				out.known = false
				return false
			}
			from, ok := t.pointerOrigin(src, decl, x.Results[0], 0)
			out.known = out.known && ok && (first || from == out.from)
			out.from, first = from, false
		}
		return out.known
	})
	if !out.known || out.from == nil && returnsEarly(decl.Body) {
		return returnedPointer{}
	}
	if out.from != nil && !isParameter(src.info, decl, out.from) {
		out.from = nil // one struct that f makes before its first return statement
	}
	t.returned[f] = out
	return out
}

// plainPointer reports whether t is a pointer to a declared struct that the copy
// can keep in a variable.
func plainPointer(t types.Type) bool {
	if !isPointerType(t) {
		return false
	}
	owner := ownerType(t)
	return owner != nil && !modeledElsewhere(owner) && owner.TypeArgs().Len() == 0 && objectType(t) == nil
}

// pointerOrigin returns the variable whose pointer e always is: a parameter, or
// the first local variable with a new struct. It returns nil for a new struct
// without a variable, and false if it cannot tell.
func (t *sourceTable) pointerOrigin(src *packageSource, decl *ast.FuncDecl, e ast.Expr, depth int) (*types.Var, bool) {
	info := src.info
	e = ast.Unparen(e)
	if depth > 8 || !plainPointer(info.TypeOf(e)) {
		return nil, false
	}
	if makesStruct(info, e) {
		return nil, true
	}
	switch x := e.(type) {
	case *ast.Ident:
		v, ok := info.Uses[x].(*types.Var)
		if !ok || !t.samePointer(src, decl, v) {
			return nil, false
		}
		if isParameter(info, decl, v) {
			return v, true
		}
		if from := madeFrom(info, decl, v); from != nil {
			first, ok := t.pointerOrigin(src, decl, from, depth+1)
			if first == nil {
				first = v
			}
			return first, ok
		}
	case *ast.UnaryExpr:
		id, ok := ast.Unparen(x.X).(*ast.Ident)
		if !ok || x.Op != token.AND {
			return nil, false
		}
		v, ok := info.Uses[id].(*types.Var)
		return v, ok && !v.IsField() && within(decl, v.Pos())
	case *ast.CallExpr:
		from, ok := t.passedOn(info, x)
		if !ok {
			return nil, false
		}
		if from == nil {
			return nil, true
		}
		if !isPointerType(info.TypeOf(from)) {
			id, ok := ast.Unparen(from).(*ast.Ident) // the variable x in x.Set(1)
			if !ok {
				return nil, false
			}
			v, ok := info.Uses[id].(*types.Var)
			return v, ok && !v.IsField() && within(decl, v.Pos())
		}
		return t.pointerOrigin(src, decl, from, depth+1)
	}
	return nil, false
}

// passedOn returns the receiver or the argument of the call c that is also its
// result, or nil if the result is a new struct.
func (t *sourceTable) passedOn(info *types.Info, c *ast.CallExpr) (ast.Expr, bool) {
	f := staticFunction(info, callee(c))
	if f == nil || !plainPointer(info.TypeOf(c)) {
		return nil, false
	}
	var recv ast.Expr
	if f.Signature().Recv() != nil {
		fun, ok := ast.Unparen(c.Fun).(*ast.SelectorExpr)
		if !ok {
			return nil, false
		}
		sel := info.Selections[fun]
		if sel == nil || sel.Kind() != types.MethodVal || len(sel.Index()) != 1 {
			return nil, false
		}
		recv = fun.X
	}
	out := t.returnsPointer(f)
	if !out.known || out.from == nil {
		return nil, out.known
	}
	if out.from == f.Signature().Recv() {
		return recv, true
	}
	params := f.Signature().Params()
	for i := range params.Len() {
		if params.At(i) == out.from && i < len(c.Args) && len(c.Args) == params.Len() {
			return c.Args[i], true
		}
	}
	return nil, false
}

// makesStruct reports whether e is new(T) or &T{…}.
func makesStruct(info *types.Info, e ast.Expr) bool {
	e = ast.Unparen(e)
	if !plainPointer(info.TypeOf(e)) {
		return false
	}
	switch x := e.(type) {
	case *ast.UnaryExpr:
		_, lit := ast.Unparen(x.X).(*ast.CompositeLit)
		return x.Op == token.AND && lit
	case *ast.CallExpr:
		return builtinName(info, x) == "new" && info.Types[x.Args[0]].IsType()
	}
	return false
}

func isParameter(info *types.Info, decl *ast.FuncDecl, v *types.Var) bool {
	f, ok := info.Defs[decl.Name].(*types.Func)
	return ok && (f.Signature().Recv() == v || slices.Contains(slices.Collect(f.Signature().Params().Variables()), v))
}

// madeFrom returns the value in the declaration of the variable v, or nil.
func madeFrom(info *types.Info, decl ast.Node, v *types.Var) ast.Expr {
	var out ast.Expr
	ast.Inspect(decl, func(n ast.Node) bool {
		switch x := n.(type) {
		case *ast.AssignStmt:
			if id, ok := x.Lhs[0].(*ast.Ident); ok && x.Tok == token.DEFINE && len(x.Lhs) == 1 && len(x.Rhs) == 1 && info.Defs[id] == v {
				out = x.Rhs[0]
			}
		case *ast.ValueSpec:
			if len(x.Names) == 1 && len(x.Values) == 1 && info.Defs[x.Names[0]] == v {
				out = x.Values[0]
			}
		}
		return out == nil
	})
	return out
}

// samePointer is fixedPointer for a variable that can also get its own value
// again, as in q = q.Limit(3).
func (t *sourceTable) samePointer(src *packageSource, decl ast.Node, v *types.Var) bool {
	if !plainPointer(v.Type()) {
		return false
	}
	uses := src.variableUses(decl)
	if uses.shared[v] {
		return false
	}
	n := uses.assigned[v]
	if n <= 1 {
		return n == 1
	}
	ast.Inspect(decl, func(node ast.Node) bool {
		if x, ok := node.(*ast.AssignStmt); ok && t.keepsPointer(src.info, x) == v {
			n--
		}
		return n > 1
	})
	return n == 1
}

// keepsPointer returns v for a statement such as v = v.Where(x).Limit(3), which
// gives v the pointer that it has. It returns nil for any other statement.
func (t *sourceTable) keepsPointer(info *types.Info, x *ast.AssignStmt) *types.Var {
	if x.Tok != token.ASSIGN || len(x.Lhs) != 1 || len(x.Rhs) != 1 {
		return nil
	}
	id, ok := x.Lhs[0].(*ast.Ident)
	if !ok {
		return nil
	}
	v, ok := info.Uses[id].(*types.Var)
	if !ok {
		return nil
	}
	e := ast.Unparen(x.Rhs[0])
	for {
		c, ok := e.(*ast.CallExpr)
		if !ok {
			break
		}
		from, ok := t.passedOn(info, c)
		if !ok || from == nil {
			return nil
		}
		e = ast.Unparen(from)
	}
	if from, ok := e.(*ast.Ident); ok && info.Uses[from] == v {
		return v
	}
	return nil
}

// passesPointer reports whether the call c makes a struct behind a pointer or
// passes one on, in a way that makePointers may follow.
func (t *sourceTable) passesPointer(info *types.Info, c *ast.CallExpr) bool {
	_, passed := t.passedOn(info, c)
	return passed || makesStruct(info, c)
}

// pointsTo returns the variable of the copy that e always points to, or nil.
func (u *copyUnit) pointsTo(e ast.Expr) *types.Var {
	e = ast.Unparen(e)
	if v := u.targets[e]; v != nil {
		return v
	}
	switch x := e.(type) {
	case *ast.Ident:
		return u.pointees[u.src.info.Uses[x]]
	case *ast.UnaryExpr:
		if x.Op == token.AND {
			return u.structVariable(x.X)
		}
	}
	return nil
}

// structVariable returns the variable of the copy for e, if e is a variable that
// holds a struct.
func (u *copyUnit) structVariable(e ast.Expr) *types.Var {
	id, ok := ast.Unparen(e).(*ast.Ident)
	if !ok {
		return nil
	}
	v, ok := u.src.info.Uses[id].(*types.Var)
	if !ok || !u.around(v) || isPointerType(v.Type()) || !plainPointer(types.NewPointer(v.Type())) ||
		u.states[v].state != nil || u.refs[v] != nil || u.known[v] != nil || u.splits[v] != nil || u.objects[v] != nil || !within(u.node, v.Pos()) {
		return nil
	}
	return u.variable(v)
}

// makePointers runs the calls in s that return such a pointer. The copy of s then
// uses their variables.
func (u *copyUnit) makePointers(s ast.Stmt) []ast.Stmt {
	if !u.c.more.chains || u.unfollowed || len(u.subst) != 0 {
		return nil
	}
	if x, ok := s.(*ast.IfStmt); ok && x.Init != nil {
		return nil
	}
	if slices.ContainsFunc(u.inputs, func(in ownInput) bool { return in.at == s && u.pointees[in.pointer] == nil }) {
		return nil // ownPointers copies s again after the struct has its variable.
	}
	for _, root := range u.roots {
		u.makeIn(root)
	}
	return u.take()
}

// makeIn looks for calls in e in the order in which Go runs them.
func (u *copyUnit) makeIn(e ast.Expr) {
	switch x := e.(type) {
	case nil, *ast.FuncLit:
	case *ast.CallExpr:
		delete(u.targets, x) // from another copy of the same code
		if fun, ok := ast.Unparen(x.Fun).(*ast.SelectorExpr); ok {
			u.makeIn(fun.X)
		}
		// from is the receiver or an argument that is also the result.
		from, follows := u.c.table.passedOn(u.src.info, x)
		if fun, ok := ast.Unparen(x.Fun).(*ast.SelectorExpr); ok {
			if follows && from == fun.X {
				follows = u.leads(from)
			} else if makesStruct(u.src.info, fun.X) {
				u.leads(fun.X)
			}
		}
		for _, a := range x.Args {
			u.makeIn(a)
		}
		if !follows || from != nil && !u.leads(from) {
			return
		}
		if !u.canHoist(x) {
			u.fail(x.Pos(), "a call that returns a pointer it was given, in a statement whose order Go leaves open")
		}
		u.targets[x] = u.runPointer(x, from)
	case *ast.ParenExpr:
		u.makeIn(x.X)
	case *ast.SelectorExpr:
		u.makeIn(x.X)
	case *ast.UnaryExpr:
		u.makeIn(x.X)
	case *ast.StarExpr:
		u.makeIn(x.X)
	case *ast.IndexExpr:
		u.makeIn(x.X)
		u.makeIn(x.Index)
	case *ast.SliceExpr:
		for _, e := range []ast.Expr{x.X, x.Low, x.High, x.Max} {
			if e != nil {
				u.makeIn(e)
			}
		}
	case *ast.TypeAssertExpr:
		u.makeIn(x.X)
	case *ast.CompositeLit:
		for _, e := range x.Elts {
			u.makeIn(e)
		}
	case *ast.KeyValueExpr:
		u.makeIn(x.Value)
	case *ast.BinaryExpr:
		u.makeIn(x.X)
		if x.Op != token.LAND && x.Op != token.LOR {
			u.makeIn(x.Y) // The right side of && may not run.
		}
	}
}

// leads reports whether e always points to one variable of the copy, or is that
// variable. A new struct gets a variable now.
func (u *copyUnit) leads(e ast.Expr) bool {
	e = ast.Unparen(e)
	if u.pointsTo(e) != nil || u.structVariable(e) != nil {
		return true
	}
	if !makesStruct(u.src.info, e) {
		return false
	}
	if !u.pure(e, false) && !(u.canHoist(e) && u.onlyCall(e)) {
		u.fail(e.Pos(), "a new struct in a statement whose order Go leaves open")
	}
	own := u.own(types.NewVar(e.Pos(), u.pkg.pkg, "made", derefType(u.src.info.TypeOf(e))))
	from := u.newStruct(e)
	u.pending = append(u.pending, u.c.assignment(own, from, token.DEFINE, e.Pos()))
	u.targets[e] = own
	return true
}

// onlyCall reports whether the current statement makes no call beside e, other than
// those that get the result of e. Go does not say whether a call runs before or
// after e reads a variable.
func (u *copyUnit) onlyCall(e ast.Expr) bool {
	found := false
	for _, root := range u.roots {
		ast.Inspect(root, func(n ast.Node) bool {
			if n == e || found {
				return false
			}
			c, ok := n.(*ast.CallExpr)
			found = found || ok && !within(c, e.Pos()) && !u.pure(c, false)
			return !found
		})
	}
	return !found
}

// newStruct is the struct that e, which is new(T) or &T{…}, points to.
func (u *copyUnit) newStruct(e ast.Expr) ast.Expr {
	if x, ok := ast.Unparen(e).(*ast.UnaryExpr); ok {
		return u.expr(x.X)
	}
	zero := &ast.CompositeLit{Lbrace: e.Pos(), Rbrace: e.Pos()}
	u.c.info.Types[zero] = types.TypeAndValue{Type: derefType(u.src.info.TypeOf(e))}
	return zero
}

// runPointer puts the code of the call e before the current statement and returns
// the variable that the result points to. That is the one that from points to, or
// a new one if from is nil.
func (u *copyUnit) runPointer(e *ast.CallExpr, from ast.Expr) *types.Var {
	var to *types.Var
	if from != nil {
		if to = u.pointsTo(from); to == nil {
			to = u.structVariable(from)
		}
	}
	v := u.value(e.Fun, false)
	if v == nil || v.code == nil || v.code.decl == nil || v.object != nil || v.code.lit != nil {
		u.fail(e.Pos(), "a call that returns a pointer, of a function that Vergo does not follow")
	}
	n, out := u.enter(v, e, false)
	_, body := n.source()
	if returnsEarly(body) {
		n.leave, n.hands, n.oneStruct = types.NewLabel(e.Pos(), n.pkg.pkg, "leave"), to, true
		done := n.whole(body)
		u.checkGives(n, e)
		u.pending = append(append(u.pending, out...), u.c.once(done.List, n.leave, e))
		return n.hands
	}
	last := body.List[len(body.List)-1].(*ast.ReturnStmt)
	before := n.whole(&ast.BlockStmt{Lbrace: body.Lbrace, List: body.List[:len(body.List)-1], Rbrace: body.Rbrace})
	n.roots = last.Results
	more := n.makePointers(last)
	found := n.pointsTo(last.Results[0])
	if found == nil && n.leads(last.Results[0]) {
		found = n.pointsTo(last.Results[0])
	}
	if found == nil || to != nil && found != to {
		u.fail(last.Pos(), "a function that returns a pointer that Vergo does not follow")
	}
	u.checkGives(n, e)
	u.pending = slices.Concat(u.pending, out, before.List, more, n.take())
	return found
}

func (u *copyUnit) checkGives(n *copyUnit, e ast.Expr) {
	if len(n.gives) != 0 {
		u.fail(e.Pos(), "a strings.Builder passed to code that has to go where the call is")
	}
}

// aliases copies a statement that only gives a pointer another name.
func (u *copyUnit) aliases(s ast.Stmt) ([]ast.Stmt, bool) {
	if !u.c.more.chains || u.unfollowed || len(u.subst) != 0 {
		return nil, false
	}
	info := u.src.info
	var name *ast.Ident
	var value ast.Expr
	switch x := s.(type) {
	case *ast.ExprStmt:
		return nil, u.targets[ast.Unparen(x.X)] != nil // Its code already ran.
	case *ast.AssignStmt:
		if v := u.c.table.keepsPointer(info, x); v != nil {
			p := u.pointees[v]
			return nil, p != nil && u.pointsTo(x.Rhs[0]) == p
		}
		if x.Tok == token.DEFINE && len(x.Lhs) > 1 && len(x.Lhs) == len(x.Rhs) {
			return u.aliasesOf(x)
		}
		if x.Tok != token.DEFINE || len(x.Lhs) != 1 || len(x.Rhs) != 1 {
			return nil, false
		}
		name, value = x.Lhs[0].(*ast.Ident), x.Rhs[0]
	case *ast.DeclStmt:
		d := x.Decl.(*ast.GenDecl)
		if len(d.Specs) != 1 {
			return nil, false
		}
		spec, ok := d.Specs[0].(*ast.ValueSpec)
		if !ok || d.Tok != token.VAR || len(spec.Names) != 1 || len(spec.Values) != 1 {
			return nil, false
		}
		name, value = spec.Names[0], spec.Values[0]
	default:
		return nil, false
	}
	v := u.alias(name, value)
	if v == nil {
		return nil, false
	}
	if p := u.pointsTo(value); p != nil {
		u.pointees[v] = p
		return nil, true
	}
	if makesStruct(info, value) {
		return []ast.Stmt{u.ownStruct(v, u.newStruct(value), s.Pos())}, true
	}
	return nil, false
}

// alias returns the variable that name defines, if it can be another name for the
// struct behind value.
func (u *copyUnit) alias(name *ast.Ident, value ast.Expr) *types.Var {
	v, ok := u.src.info.Defs[name].(*types.Var)
	if !ok || !types.Identical(v.Type(), u.src.info.TypeOf(value)) || u.states[v].state != nil || u.revealed[v] != nil || !u.c.table.samePointer(u.src, u.decl, v) {
		return nil
	}
	return v
}

// aliasesOf is aliases for a statement such as req, resp := new(Msg), new(Msg).
func (u *copyUnit) aliasesOf(x *ast.AssignStmt) ([]ast.Stmt, bool) {
	rest := &ast.AssignStmt{TokPos: x.TokPos, Tok: x.Tok}
	for i, e := range x.Lhs {
		if v := u.alias(e.(*ast.Ident), x.Rhs[i]); v != nil && (u.pointsTo(x.Rhs[i]) != nil || u.leads(x.Rhs[i])) {
			u.pointees[v] = u.pointsTo(x.Rhs[i])
			continue
		}
		rest.Lhs, rest.Rhs = append(rest.Lhs, e), append(rest.Rhs, x.Rhs[i])
	}
	switch len(rest.Lhs) {
	case 0:
		return nil, true
	case len(x.Lhs):
		return nil, false
	}
	return []ast.Stmt{u.generic(rest).(ast.Stmt)}, true
}

// steady reports whether e has the same value, and no effect, wherever it runs,
// for expressions that only a copy with chains follows. See pure.
func (u *copyUnit) steady(e ast.Expr, later bool) bool {
	if !u.c.more.chains {
		return false
	}
	info := u.src.info
	e = ast.Unparen(e)
	if u.pointsTo(e) != nil {
		return true
	}
	switch x := e.(type) {
	case *ast.UnaryExpr:
		// Nobody can tell when Go makes a struct.
		return makesStruct(info, x) && u.pure(x.X, later)
	case *ast.SelectorExpr:
		sel := info.Selections[x]
		if sel != nil && sel.Kind() == types.FieldVal {
			p := u.pointsTo(x.X)
			return p != nil && appendFields(nil, p.Type(), sel.Index(), false) != nil && u.leavesAlone(types.NewPointer(p.Type()))
		}
		return sel != nil && sel.Kind() == types.MethodVal && isPointerType(sel.Obj().(*types.Func).Signature().Recv().Type()) &&
			(u.pointsTo(x.X) != nil || u.structVariable(x.X) != nil)
	case *ast.CallExpr:
		if makesStruct(info, x) {
			return true
		}
		if name := builtinName(info, x); name == "len" || name == "cap" {
			switch t := info.TypeOf(x.Args[0]).Underlying().(type) {
			case *types.Slice:
				return u.pure(x.Args[0], later)
			case *types.Basic:
				return t.Info()&types.IsString != 0 && u.pure(x.Args[0], later)
			}
		}
	}
	return false
}

// leavesAlone reports whether no call in the expression that canHoist is about can
// change the struct behind a pointer of this type, because nothing that a call
// gets leads to one. So the read of f.Max can wait for the call of Where in
//
//	q.Where("name", f.Name).Limit(f.Max)
//
// The struct is a variable of the copy. No model has its address in a package
// variable, where a call could also find it.
func (u *copyUnit) leavesAlone(pointer types.Type) bool {
	if u.hoisting == nil {
		return false
	}
	info, ok := u.src.info, true
	gets := func(e ast.Expr) {
		t := info.TypeOf(e)
		hides := func(t types.Type) bool { // Its type does not say what it leads to.
			switch t.Underlying().(type) {
			case *types.Signature, *types.Interface:
				return true
			}
			return false
		}
		ok = ok && t != nil && !reachesType(t, hides, map[types.Type]bool{}) && u.src.apart(pointer, t)
	}
	ast.Inspect(u.hoisting, func(n ast.Node) bool {
		switch x := n.(type) {
		case *ast.FuncLit:
			ok = false
		case *ast.CallExpr:
			if info.Types[x.Fun].IsType() || info.Types[x.Fun].IsBuiltin() {
				break
			}
			if staticFunction(info, callee(x)) == nil {
				ok = false // It can be a literal that uses the struct.
				break
			}
			if fun, is := ast.Unparen(x.Fun).(*ast.SelectorExpr); is && info.Selections[fun] != nil {
				gets(fun.X)
			}
			for _, a := range x.Args {
				gets(a)
			}
		}
		return ok
	})
	return ok
}

// newLiteral returns the struct in the copied expression &T{…}, or nil.
func newLiteral(e ast.Expr) *ast.CompositeLit {
	x, ok := ast.Unparen(e).(*ast.UnaryExpr)
	if !ok || x.Op != token.AND {
		return nil
	}
	lit, _ := ast.Unparen(x.X).(*ast.CompositeLit)
	return lit
}

// fieldOfMade copies a selection from a pointer to the variable x. The field can
// be in a struct that x embeds.
func (u *copyUnit) fieldOfMade(x *types.Var, e *ast.SelectorExpr) ast.Expr {
	sel := u.src.info.Selections[e]
	if sel == nil || sel.Kind() != types.FieldVal || len(u.subst) != 0 {
		return nil
	}
	path := appendFields(nil, x.Type(), sel.Index(), false)
	if path == nil {
		return nil // An embedded pointer leads to the field.
	}
	var out ast.Expr = u.c.use(x, e.Pos())
	t := x.Type()
	for _, s := range path {
		n := &ast.SelectorExpr{X: out, Sel: u.c.use(s.field, e.Sel.Pos())}
		u.c.info.Selections[n] = u.c.chooseField(t, s.field)
		tv := u.c.addressable()
		tv.Type = s.field.Type()
		u.c.info.Types[n] = tv
		out, t = n, s.field.Type()
	}
	return out
}

// lendsSeveral reports whether the call e of v passes the addresses of two
// variables, or of one that is not its first argument. A model has room for one
// struct that a function lends, so the code has to go where the call is.
func (u *copyUnit) lendsSeveral(v *functionValue, e *ast.CallExpr) bool {
	if !u.c.more.chains || v.code.decl == nil || !sameModule(u.pkg.pkg, v.code.fn.Pkg()) {
		return false
	}
	args := e.Args
	if len(v.captures) != 0 {
		args = append([]ast.Expr{ast.Unparen(e.Fun).(*ast.SelectorExpr).X}, args...)
	}
	return slices.ContainsFunc(args[min(1, len(args)):], func(a ast.Expr) bool { return u.pointsTo(a) != nil })
}
