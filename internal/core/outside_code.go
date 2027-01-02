package core

import (
	"go/ast"
	"go/constant"
	"go/token"
	"go/types"
	"maps"
	"slices"
	"strings"

	"golang.org/x/tools/go/ssa"
)

// Code from outside can get a function from the checked code, or give it one:
//
//	m.Range(func(k string, v int) bool { n += v; return true })
//	for k, v := range s.All() { n += v }
//
// Vergo assumes that the code outside calls the function only before it returns,
// see callbacksText. The copy of the function then has a loop in place of the call:
//
//	n := times()
//	for range n {
//		k, v := gives()
//		... // the body of the function
//	}
//
// Nothing is known about how often the loop runs, or about k and v. What the
// function returns has no effect, because the code outside may ignore it.
//
// The functions times and gives have no body. This file makes such a stand for
// everything that the copy asks code from outside, and lowers its calls as in
// unknown_calls.go. Their names are not Go names, so no other function has one.

const (
	standPrefix = "vergo·"

	standCall   = "call"   // runs the function or method behind the first argument
	standTimes  = "times"  // how often it calls the functions that it got
	standGives  = "gives"  // what it passes to one of them
	standChoice = "choice" // which one of two it calls
	standChild  = "child"  // a context made from the first argument
	standValue  = "value"  // a value that a context has, and whether it has it
	standType   = "type"   // the first argument as another interface, or nil
	standMark   = "mark"   // says that the model relies on what is known about contexts

	// After the name of a call, these say which question about it an answer is for.
	askedTimes  = "·times"
	askedGives  = "·gives"
	askedChoice = "·choice"
	askedType   = "·type"
	// contextsUsed is among the unknown calls if standMark is.
	contextsUsed = "·contexts"
)

const (
	callbacksText = "These calls get a function from the checked code, or return one that it loops over: %s. Vergo assumes that code from outside calls such a function only before the call or the loop ends, one call at a time, and at most as often as an int can count. It can pass any arguments. A function that it returns for a loop is not nil."
	contextsText  = "Every context.Context behaves as package context documents: once the channel from Done is closed, Err returns an error, and always the same one. WithCancel, WithDeadline, WithTimeout and WithValue return a new context and change nothing else, and neither do the timers of package time."
)

// standFor splits the name of a stand into its kind and the call that it is about.
func standFor(f *ssa.Function) (kind, name string) {
	if f == nil {
		return "", ""
	}
	rest, ok := strings.CutPrefix(f.Name(), standPrefix)
	if !ok {
		return "", ""
	}
	parts := strings.Split(rest, "·")
	if len(parts) != 3 {
		return "", ""
	}
	return parts[0], parts[1]
}

// standText says for people what a stand or a model of a standard function is.
func standText(f *ssa.Function) string {
	switch kind, name := standFor(f); kind {
	case "":
	case standChoice:
		return "the choice of a select statement"
	case standMark:
		return "the use of a context"
	case standType:
		return "the type of a " + name
	case standCall, standChild, standValue:
		return name + "(...)"
	case standTimes:
		return "how often " + name + " calls its function"
	default:
		return "what " + name + " gives its function"
	}
	if f != nil && digestFunction(f) != "" {
		return "sha256.Sum256(...)"
	}
	return ""
}

// calledNames sorts the names of unknown calls into those that the report lists,
// those that get or return a function, and whether contexts matter.
func calledNames(calls []string) (plain, callbacks []string, contexts bool) {
	for _, c := range calls {
		name, question, asked := strings.Cut(c, "·")
		if name == "" {
			contexts = true
			continue
		}
		if steadyQuestion(c) != 0 {
			continue // See steadyText.
		}
		if asked && question == askedType[len("·"):] {
			continue // It runs no code.
		}
		if isRandom(name) || name == parseFloatName {
			continue // These calls have their own named assumptions.
		}
		plain = append(plain, name)
		if asked && question == askedTimes[len("·"):] {
			callbacks = append(callbacks, name)
		}
	}
	slices.Sort(plain)
	slices.Sort(callbacks)
	return slices.Compact(plain), slices.Compact(callbacks), contexts
}

// stand returns a call of a new function without a body.
func (u *copyUnit) stand(kind, name string, params []types.Type, variadic bool, results []types.Type, args []ast.Expr, pos token.Pos) *ast.CallExpr {
	return u.bodyless(standPrefix+kind+"·"+strings.ReplaceAll(name, "·", ".")+"·", params, variadic, results, args, pos)
}

// bodyless returns a call of a new function without a body.
func (u *copyUnit) bodyless(name string, params []types.Type, variadic bool, results []types.Type, args []ast.Expr, pos token.Pos) *ast.CallExpr {
	c := u.c
	tuple := func(list []types.Type) *types.Tuple {
		var vars []*types.Var
		for _, t := range list {
			vars = append(vars, types.NewParam(pos, u.pkg.pkg, "", t))
		}
		return types.NewTuple(vars...)
	}
	sig := types.NewSignatureType(nil, nil, nil, tuple(params), tuple(results), variadic)
	fn := types.NewFunc(pos, u.pkg.pkg, u.pkg.unique(name), sig)
	fields := func(list []types.Type) *ast.FieldList {
		out := &ast.FieldList{Opening: pos, Closing: pos}
		for range list {
			out.List = append(out.List, &ast.Field{Type: &ast.Ident{NamePos: pos, Name: "_"}})
		}
		return out
	}
	c.add(u.pkg, u.src, u.decl, &ast.FuncDecl{Name: c.definition(fn), Type: &ast.FuncType{Func: pos, Params: fields(params), Results: fields(results)}})
	call := &ast.CallExpr{Fun: c.use(fn, pos), Lparen: pos, Args: args, Rparen: pos}
	switch len(results) {
	case 1:
		c.info.Types[call] = types.TypeAndValue{Type: results[0]}
	default:
		c.info.Types[call] = types.TypeAndValue{Type: sig.Results()}
	}
	return call
}

// define returns a statement that declares a variable for each result of call.
func (u *copyUnit) defineResults(call *ast.CallExpr, results []types.Type, name string) (ast.Stmt, []*types.Var) {
	pos := call.Pos()
	if len(results) == 0 {
		return &ast.ExprStmt{X: call}, nil
	}
	set := &ast.AssignStmt{TokPos: pos, Tok: token.DEFINE, Rhs: []ast.Expr{call}}
	var vars []*types.Var
	for _, t := range results {
		v := types.NewVar(pos, u.pkg.pkg, name, t)
		u.owned[v] = true
		vars = append(vars, v)
		set.Lhs = append(set.Lhs, u.c.definition(v))
	}
	return set, vars
}

// outsideCallee reports whether the call x runs code from outside, as far as the
// copy knows. Lowering checks that no type behind an interface is known.
func (u *copyUnit) outsideCallee(x *ast.CallExpr) bool {
	info := u.src.info
	if !u.c.unknown || info.Types[x.Fun].IsType() || info.Types[x.Fun].IsBuiltin() {
		return false
	}
	switch f := ast.Unparen(x.Fun).(type) {
	case *ast.SelectorExpr:
		sel := info.Selections[f]
		if sel == nil {
			return false
		}
		if sel.Kind() == types.MethodVal {
			return types.IsInterface(sel.Recv()) && isDependency(sel.Recv()) && u.behind(f.X) == nil
		}
		return sel.Kind() == types.FieldVal && u.recordAt(f.X) == nil
	case *ast.Ident:
		return u.unknownFunction(f)
	}
	return false
}

// unknownFunction reports whether e is a function that the checked code got from
// somewhere, so that the copy can pass it on as an ordinary value.
func (u *copyUnit) unknownFunction(e ast.Expr) bool {
	if !u.c.unknown || !isFunctionType(u.src.info.TypeOf(e)) {
		return false
	}
	switch x := ast.Unparen(e).(type) {
	case *ast.Ident:
		if u.ready[x] != nil {
			return true
		}
		o, ok := u.src.info.Uses[x].(*types.Var)
		return ok && u.around(o) && u.known[o] == nil && !u.canceled[o]
	case *ast.SelectorExpr:
		sel := u.src.info.Selections[x]
		return sel != nil && sel.Kind() == types.FieldVal && u.recordAt(x.X) == nil
	}
	return false
}

// handsFunction reports whether x gives code from outside a function that the
// copy knows.
func (u *copyUnit) handsFunction(x *ast.CallExpr) bool {
	if !slices.ContainsFunc(x.Args, func(a ast.Expr) bool {
		return isFunctionType(u.src.info.TypeOf(a)) && !u.src.info.Types[a].IsNil() && !u.unknownFunction(a)
	}) {
		return false
	}
	return u.outsideCallee(x)
}

// allHanded reports whether every function literal in the declaration goes to
// code from outside, or to a variable that the code only calls or gives to code
// from outside. Their bodies then share the variables of the copy.
func (u *copyUnit) allHanded() bool {
	info := u.src.info
	handed, found := map[ast.Expr]bool{}, false
	ast.Inspect(u.decl, func(n ast.Node) bool {
		if x, ok := n.(*ast.CallExpr); ok {
			if !u.c.unknown {
				return true
			}
			if f, ok := ast.Unparen(x.Fun).(*ast.SelectorExpr); ok {
				if sel := info.Selections[f]; sel == nil || sel.Kind() == types.MethodVal && !types.IsInterface(sel.Recv()) {
					return true
				}
			} else if id, ok := ast.Unparen(x.Fun).(*ast.Ident); !ok {
				return true
			} else if _, variable := info.Uses[id].(*types.Var); !variable {
				return true
			}
			for _, a := range x.Args {
				handed[ast.Unparen(a)] = true
			}
		}
		return true
	})
	uses := map[types.Object]int{} // other uses of a variable
	ast.Inspect(u.decl, func(n ast.Node) bool {
		switch x := n.(type) {
		case *ast.CallExpr:
			if id, ok := ast.Unparen(x.Fun).(*ast.Ident); ok && info.Uses[id] != nil {
				uses[info.Uses[id]]--
			}
			for _, a := range x.Args {
				if id, ok := ast.Unparen(a).(*ast.Ident); ok && handed[id] && info.Uses[id] != nil {
					uses[info.Uses[id]]--
				}
			}
		case *ast.Ident:
			if o := info.Uses[x]; o != nil {
				uses[o]++
			}
		}
		return true
	})
	ast.Inspect(u.decl, func(n ast.Node) bool {
		x, ok := n.(*ast.AssignStmt)
		if !ok || x.Tok != token.DEFINE || len(x.Lhs) != len(x.Rhs) {
			return true
		}
		for i, e := range x.Rhs {
			if o := info.Defs[x.Lhs[i].(*ast.Ident)]; o != nil && u.uses.assigned[o] == 1 && uses[o] == 0 {
				handed[ast.Unparen(e)] = true
			}
		}
		return true
	})
	all := true
	ast.Inspect(u.decl, func(n ast.Node) bool {
		if lit, ok := n.(*ast.FuncLit); ok {
			found, all = true, all && handed[lit]
		}
		return true
	})
	u.c.sharing = u.c.sharing || found && all
	return u.c.shares && found && all
}

// calledName names what the call x runs, for people. It is the name that
// lowering.unknownName gives, as far as the source shows it.
func (u *copyUnit) calledName(fun ast.Expr) string {
	info := u.src.info
	owner := func(t types.Type) string {
		if named, ok := types.Unalias(derefType(t)).(*types.Named); ok {
			return named.Obj().Name() + "."
		}
		return ""
	}
	switch f := ast.Unparen(fun).(type) {
	case *ast.SelectorExpr:
		if sel := info.Selections[f]; sel != nil {
			return owner(sel.Recv()) + f.Sel.Name
		}
	case *ast.Ident:
		return u.decl.Name.Name + "." + f.Name
	}
	return "a function value in " + u.decl.Name.Name
}

// handOver copies the call x, which gives functions to code from outside. It
// returns the statements for the call and its results.
func (u *copyUnit) handOver(x *ast.CallExpr) ([]ast.Stmt, []*types.Var) {
	info, pos := u.src.info, x.Pos()
	name := u.calledName(x.Fun)
	sig := u.typ(info.TypeOf(x.Fun), pos).Underlying().(*types.Signature)
	fun := ast.Unparen(x.Fun)
	if s, ok := fun.(*ast.SelectorExpr); ok {
		if sel := info.Selections[s]; sel.Kind() == types.MethodVal {
			fun = s.X
		}
	}
	params, args := []types.Type{u.typ(info.TypeOf(fun), pos)}, []ast.Expr{u.expr(fun)}
	var handed []ast.Expr // the functions, in a form that expand takes
	var before []ast.Stmt
	old := u.comparisons
	defer func() { u.comparisons = old }()
	known := map[ast.Expr]*functionValue{}
	for e, v := range old {
		known[e] = v
	}
	for i, a := range x.Args {
		t := info.TypeOf(a)
		if !isFunctionType(t) || u.unknownFunction(a) {
			var p types.Type
			switch n := sig.Params().Len(); {
			case sig.Variadic() && i >= n-1 && !x.Ellipsis.IsValid():
				p = sig.Params().At(n - 1).Type().(*types.Slice).Elem()
				if holdsFunctions(p) {
					u.fail(a.Pos(), "a list of functions that code from outside gets")
				}
			case len(x.Args) != n:
				u.fail(a.Pos(), "the results of one call are the arguments of a call that gets a function")
			default:
				p = sig.Params().At(i).Type()
			}
			params, args = append(params, p), append(args, u.expr(a))
			continue
		}
		v := u.mustValue(a, true)
		if v.code == nil {
			continue // Calling nil would panic, so the code outside does not.
		}
		if v.code.loop != nil {
			u.fail(a.Pos(), unknownYield)
		}
		if !slices.ContainsFunc(v.captures, func(c capture) bool { return !c.stable }) {
			// The captures are variables, so nothing can tell when Go reads them.
		} else if slices.ContainsFunc(x.Args, func(b ast.Expr) bool { return a != b && !u.pure(b, false) }) || !u.pure(fun, false) {
			u.fail(a.Pos(), "a function that keeps the result of a call, beside another call")
		}
		kept, out := u.keep(&functionVar{elements: []*functionValue{v}}, a.Pos())
		before = append(before, out...)
		stand := &ast.Ident{NamePos: a.Pos(), Name: "handed"}
		known[stand] = kept.elements[0]
		handed = append(handed, stand)
	}
	var results []types.Type
	for v := range sig.Results().Variables() {
		results = append(results, v.Type())
	}
	call, vars := u.defineResults(u.stand(standCall, name, params, false, results, args, pos), results, "answer")
	out := append(before, call)
	u.comparisons = known
	return append(out, u.runs(name, handed, x)...), vars
}

// runs is a loop in which code from outside calls one of the functions in each
// pass.
func (u *copyUnit) runs(name string, handed []ast.Expr, x ast.Node) []ast.Stmt {
	if len(handed) == 0 {
		return nil
	}
	pos := x.Pos()
	var pass func(list []ast.Expr) []ast.Stmt
	pass = func(list []ast.Expr) []ast.Stmt {
		if len(list) > 1 {
			cond := u.stand(standChoice, name, nil, false, []types.Type{types.Typ[types.Bool]}, nil, pos)
			return []ast.Stmt{&ast.IfStmt{If: pos, Cond: cond,
				Body: &ast.BlockStmt{Lbrace: pos, List: pass(list[:1]), Rbrace: x.End()},
				Else: &ast.BlockStmt{Lbrace: pos, List: pass(list[1:]), Rbrace: x.End()},
			}}
		}
		v := u.comparisons[list[0]]
		var types []types.Type
		for p := range v.code.sig.Params().Variables() {
			types = append(types, p.Type())
		}
		if v.code.sig.Variadic() {
			u.fail(pos, "a variadic function that code from outside gets")
		}
		call := &ast.CallExpr{Fun: list[0], Lparen: pos, Rparen: x.End() - 1}
		var out []ast.Stmt
		if len(types) != 0 {
			set, vars := u.defineResults(u.stand(standGives, name, nil, false, types, nil, pos), types, "given")
			out = append(out, set)
			ready := map[ast.Expr]ast.Expr{}
			for i, v := range vars {
				id := &ast.Ident{NamePos: pos, Name: v.Name()}
				ready[id] = u.c.use(vars[i], pos)
				call.Args = append(call.Args, id)
			}
			old := u.ready
			u.ready = ready
			defer func() { u.ready = old }()
		}
		code, _ := u.expand(v, call, nil)
		return append(out, code...)
	}
	var body []ast.Stmt
	u.inner(true, func() { body = pass(handed) })
	return u.repeated(name, body, x)
}

// repeated runs body as often as code from outside wants. A range over the count
// would test it after each pass, which proofs handle less well.
func (u *copyUnit) repeated(name string, body []ast.Stmt, x ast.Node) []ast.Stmt {
	pos, integer := x.Pos(), types.Type(types.Typ[types.Int])
	count, vars := u.defineResults(u.stand(standTimes, name, nil, false, []types.Type{integer}, nil, pos), []types.Type{integer}, "times")
	pass := types.NewVar(pos, u.pkg.pkg, "pass", integer)
	u.owned[pass] = true
	more := &ast.BinaryExpr{X: u.c.use(pass, pos), OpPos: pos, Op: token.LSS, Y: u.c.use(vars[0], pos)}
	u.c.info.Types[more] = types.TypeAndValue{Type: types.Typ[types.Bool]}
	loop := &ast.ForStmt{
		For:  pos,
		Init: &ast.AssignStmt{Lhs: []ast.Expr{u.c.definition(pass)}, TokPos: pos, Tok: token.DEFINE, Rhs: []ast.Expr{u.c.constant(constant.MakeInt64(0), integer, pos)}},
		Cond: more,
		Post: &ast.IncDecStmt{X: u.c.use(pass, pos), TokPos: pos, Tok: token.INC},
		Body: &ast.BlockStmt{Lbrace: pos, List: body, Rbrace: x.End()},
	}
	return []ast.Stmt{count, loop}
}

// eachOutside copies a loop over an iterator from outside, or returns nil.
func (u *copyUnit) eachOutside(x *ast.RangeStmt, label types.Object) []ast.Stmt {
	info, pos := u.src.info, x.Pos()
	if !u.c.unknown {
		return nil
	}
	sig, ok := info.TypeOf(x.X).Underlying().(*types.Signature)
	if !ok || sig.Params().Len() != 1 {
		return nil
	}
	yield, ok := u.typ(sig.Params().At(0).Type(), pos).Underlying().(*types.Signature)
	if !ok {
		return nil
	}
	var out []ast.Stmt
	name := ""
	if call, ok := ast.Unparen(x.X).(*ast.CallExpr); ok && !u.handsFunction(call) && u.outsideCallee(call) {
		// Vergo assumes that the loop over what the call returns ends, so this is not nil.
		name = u.calledName(call.Fun)
		set, _ := u.defineResults(u.expr(call).(*ast.CallExpr), []types.Type{u.typ(info.TypeOf(call), pos)}, "each")
		set.(*ast.AssignStmt).Lhs[0] = &ast.Ident{NamePos: pos, Name: "_"}
		set.(*ast.AssignStmt).Tok = token.ASSIGN
		out = append(out, set)
	} else if u.unknownFunction(x.X) {
		name = u.calledName(x.X)
		out = append(out, &ast.ExprStmt{X: u.stand(standCall, name, []types.Type{u.typ(info.TypeOf(x.X), pos)}, false, nil, []ast.Expr{u.expr(x.X)}, pos)})
	} else {
		return nil
	}
	var results []types.Type
	for v := range yield.Params().Variables() {
		results = append(results, v.Type())
	}
	var body []ast.Stmt
	u.inner(true, func() {
		if x.Key != nil {
			set := &ast.AssignStmt{TokPos: pos, Tok: x.Tok, Rhs: []ast.Expr{u.stand(standGives, name, nil, false, results, nil, pos)}}
			vars := []ast.Expr{x.Key, x.Value}
			for i := range results {
				var to ast.Expr = &ast.Ident{NamePos: pos, Name: "_"}
				if vars[i] != nil {
					if id, ok := ast.Unparen(vars[i]).(*ast.Ident); !ok {
						u.fail(vars[i].Pos(), "a loop over an iterator that assigns to something other than a variable")
					} else if id.Name != "_" {
						if u.states[info.ObjectOf(id)].state != nil {
							u.fail(id.Pos(), "a function literal changes "+id.Name+", which belongs to a loop over an iterator from outside")
						}
						to = u.expr(id)
					}
				}
				set.Lhs = append(set.Lhs, to)
			}
			body = append(body, set)
		}
		body = append(body, u.block(x.Body.List)...)
	})
	loop := u.repeated(name, body, x)
	if label != nil {
		loop[1] = &ast.LabeledStmt{Label: u.c.definition(u.object(label)), Colon: pos, Stmt: loop[1]}
	}
	return append(out, loop...)
}

// outsideStmt copies a statement about code from outside or a context.
func (u *copyUnit) outsideStmt(s ast.Stmt) ([]ast.Stmt, bool) {
	if !u.c.unknown {
		return nil, false
	}
	hands := func(e ast.Expr) *ast.CallExpr {
		if c, ok := ast.Unparen(e).(*ast.CallExpr); ok && u.handsFunction(c) {
			return c
		}
		return nil
	}
	switch x := s.(type) {
	case *ast.ExprStmt:
		if c := hands(x.X); c != nil {
			out, _ := u.handOver(c)
			return out, true
		}
	case *ast.AssignStmt:
		if len(x.Rhs) != 1 || len(x.Lhs) < 2 {
			break
		}
		if c := hands(x.Rhs[0]); c != nil && u.canHoist(c) {
			out, vars := u.handOver(c)
			return append(out, u.assignEach(x, vars)...), true
		}
	case *ast.ReturnStmt:
		if len(x.Results) != 1 {
			break
		}
		if c := hands(x.Results[0]); c != nil && u.inside == nil && u.src.info.TypeOf(c) != nil {
			if t, ok := u.src.info.TypeOf(c).(*types.Tuple); ok && t.Len() > 1 {
				out, vars := u.handOver(c)
				n := &ast.ReturnStmt{Return: x.Return}
				for _, v := range vars {
					n.Results = append(n.Results, u.c.use(v, x.Pos()))
				}
				return append(out, n), true
			}
		}
	}
	return u.contextStmt(s)
}

// assignEach is the assignment x with the variables in place of its call.
func (u *copyUnit) assignEach(x *ast.AssignStmt, vars []*types.Var) []ast.Stmt {
	one := *x
	one.Rhs = nil
	if out, ok := u.declares(&one); ok {
		set := out[0].(*ast.AssignStmt)
		for _, v := range vars {
			set.Rhs = append(set.Rhs, u.c.use(v, x.Pos()))
		}
		return out
	}
	n := u.generic(&one).(*ast.AssignStmt)
	for _, v := range vars {
		n.Rhs = append(n.Rhs, u.c.use(v, x.Pos()))
	}
	return []ast.Stmt{n}
}

// outsideExpr copies a call with one result that gives a function to code from
// outside, or returns nil.
func (u *copyUnit) outsideExpr(x *ast.CallExpr) ast.Expr {
	if !u.handsFunction(x) {
		return u.contextExpr(x)
	}
	if _, tuple := u.src.info.TypeOf(x).(*types.Tuple); tuple || !u.canHoist(x) {
		u.fail(x.Pos(), "a call that gives a function to code from outside, in this place")
	}
	out, vars := u.handOver(x)
	u.pending = append(u.pending, out...)
	return u.c.use(vars[0], x.Pos())
}

// standStep lowers a call of a stand.
func (l *lowering) standStep(b *ssa.BasicBlock, j int, c *ssa.Call, env bindings, checks []*Expr, stores []ReceiverStore) (*Node, error) {
	kind, name := standFor(c.Call.StaticCallee())
	var err error
	switch kind {
	case standMark:
		l.asks(contextsUsed)
		return nil, nil
	case standTimes:
		env[c], err = l.unknownAnswer(c, name+askedTimes, c.Type())
		return nil, err
	case standGives:
		env[c], err = l.unknownAnswer(c, name+askedGives, c.Type())
		return nil, err
	case standChoice:
		env[c], err = l.unknownAnswer(c, name+askedChoice, c.Type())
		return nil, err
	}
	x := l.value(env, c.Call.Args[0])
	if x == nil {
		return nil, l.unresolvedArgument(c)
	}
	if kind == standType {
		// The answer can be nil, as it is for a nil x.
		if err := l.unlisted(c, x, "type assertion to an interface on a value that can have a type of the checked code"); err != nil {
			return nil, err
		}
		env[c], err = l.unknownAnswer(c, name+askedType, c.Type())
		return nil, err
	}
	var null *Expr // whether x is nil
	if l.p.Records[x.Type].Variant {
		is, known := l.knownKind(x, 0)
		if null = kindTest(l.field(x, variantKind), 0); known {
			null = boolLiteral(is)
		}
	} else if x.Type == dependencyFlag {
		null = &Expr{Op: "==", Type: "bool", Args: []*Expr{x, {Op: "const", Type: dependencyFlag, Value: "false"}}}
		if nonNil(l.facts, x) {
			null = boolLiteral(false)
		} else if x.Op == "const" {
			null = boolLiteral(true)
		}
	} else {
		return nil, l.fail(c, "call of code from outside through a value that has no model")
	}
	if null.Op != "const" {
		if !l.work.charge(1+len(b.Instrs)-j, maxIRSize) {
			return nil, l.fail(c, "excessive path expansion").because(errLimit)
		}
		return walkBranch(&Node{Checks: checks, ReceiverStores: stores}, null, env, maps.Clone[bindings], func(path bindings, edge int) (*Node, error) {
			if edge == 0 {
				n := &Node{Kind: "panic"}
				l.p.locations.exits[n] = l.site(c)
				return n, nil
			}
			facts := l.facts
			defer func() { l.facts = facts }()
			if x.Type == dependencyFlag {
				l.facts = append(slices.Clip(facts), errorFact{x, true})
			} else {
				l.facts = learnPointer(facts, null, false)
			}
			return l.walkTail(b, j, path, nil, nil)
		})
	}
	if null.Value == "true" {
		n := &Node{Kind: "panic", Checks: checks, ReceiverStores: stores}
		l.p.locations.exits[n] = l.site(c)
		return n, nil
	}
	if err := l.exchange(env, c); err != nil {
		return nil, err
	}
	switch kind {
	case standChild:
		l.asks(contextsUsed)
		t := l.typ(c.Type())
		switch {
		case t == dependencyFlag:
			env[c] = &Expr{Op: "const", Type: dependencyFlag, Value: "true"}
		case l.p.Records[t].Variant:
			e := l.zeroRecord(t)
			e.Args[variantKind] = kindLiteral(otherKind)
			env[c] = e
		default:
			return nil, l.fail(c, "result of type "+c.Type().String()+outsideResult).because(errOutsideResult)
		}
		return nil, nil
	case standValue:
		env[c], err = l.unknownAnswer(c, name, c.Type())
		return nil, err
	}
	// The call would have to follow the method of a known type.
	if err := l.unlisted(c, x, "call that gives a function to a method of a type that the checked code puts into an interface"); err != nil {
		return nil, err
	}
	env[c], err = l.unknownAnswer(c, name, c.Type())
	return nil, err
}

// unlisted returns an error if the interface x can hold a type that its model
// lists, which is one of the checked code.
func (l *lowering) unlisted(c *ssa.Call, x *Expr, why string) error {
	if x.Type != dependencyFlag && !l.p.Records[x.Type].Variant {
		return l.fail(c, "value from outside that has no model")
	}
	for i := range l.p.Records[x.Type].Types {
		if is, known := l.knownKind(x, i+1); is || !known {
			return l.fail(c, why)
		}
	}
	return nil
}

// asks notes a call that has no answer.
func (l *lowering) asks(name string) {
	if !slices.Contains(l.p.Unknown, name) {
		l.p.Unknown = append(l.p.Unknown, name)
		slices.Sort(l.p.Unknown)
	}
}
