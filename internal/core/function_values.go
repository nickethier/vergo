package core

import (
	"fmt"
	"go/ast"
	"go/constant"
	"go/token"
	"go/types"
	"slices"
)

// This file finds out which function an expression is. See function_copies.go.

func (u *copyUnit) mustValue(e ast.Expr, held bool) *functionValue {
	v := u.value(e, held)
	if v == nil {
		u.fail(e.Pos(), "Vergo cannot tell which function this is")
	}
	return v
}

func (u *copyUnit) mustList(e ast.Expr) *functionVar {
	l := u.list(e)
	if l == nil {
		u.failBecause(e.Pos(), unknownList, errReturnedList)
	}
	return l
}

// value returns the function that e always is, or nil. A held value outlives
// the call or statement that it is a part of.
func (u *copyUnit) value(e ast.Expr, held bool) *functionValue {
	if v := u.comparisons[e]; v != nil {
		return v
	}
	if v := u.found[e]; v != nil {
		delete(u.found, e)
		return v
	}
	info := u.src.info
	switch x := e.(type) {
	case *ast.ParenExpr:
		return u.value(x.X, held)
	case *ast.Ident:
		switch o := info.Uses[x].(type) {
		case *types.Nil:
			return &functionValue{}
		case *types.Func:
			return &functionValue{code: u.c.declared(o, u.typeArguments(x), nil, x.Pos())}
		default:
			if known := u.knownVariable(o); known != nil && !known.list {
				return known.elements[0]
			}
		}
	case *ast.IndexExpr:
		if known := u.listVariable(x.X); known != nil {
			v := u.elementAt(known, x)
			if v == nil {
				u.fail(x.Pos(), "Vergo cannot tell which function of the list this is")
			}
			return v
		}
		if v := u.entryAt(x); v != nil {
			return v
		}
		return u.instance(x.X, held)
	case *ast.IndexListExpr:
		return u.instance(x.X, held)
	case *ast.SelectorExpr:
		sel := info.Selections[x]
		if sel == nil {
			if f, ok := info.Uses[x.Sel].(*types.Func); ok {
				return &functionValue{code: u.c.declared(f, u.typeArguments(x.Sel), nil, x.Pos())}
			}
			if known := u.holds(x); known != nil && !known.list {
				return known.elements[0]
			}
			return nil
		}
		if sel.Kind() == types.MethodVal {
			return u.method(x, sel)
		}
		if lit := u.expression(x, sel); lit != nil {
			return u.literal(lit, held)
		}
		if known := u.functionField(x); known != nil && !known.list {
			return known.elements[0]
		}
	case *ast.CompositeLit:
		return u.record(x, held)
	case *ast.FuncLit:
		return u.literal(x, held)
	case *ast.CallExpr:
		if info.Types[x.Fun].IsType() {
			return u.value(x.Args[0], held)
		}
		if t := info.TypeOf(x); isFunctionType(t) || isFunctionStruct(t) {
			return u.made(x, held)
		}
	}
	return nil
}

func (u *copyUnit) instance(e ast.Expr, held bool) *functionValue {
	switch x := e.(type) {
	case *ast.Ident:
		if _, ok := u.src.info.Instances[x]; ok {
			return u.value(x, held)
		}
	case *ast.SelectorExpr:
		if _, ok := u.src.info.Instances[x.Sel]; ok {
			return u.value(x, held)
		}
	}
	return nil
}

func (u *copyUnit) typeArguments(id *ast.Ident) []types.Type {
	inst, ok := u.src.info.Instances[id]
	if !ok {
		return nil
	}
	var out []types.Type
	for t := range inst.TypeArgs.Types() {
		out = append(out, u.typ(t, id.Pos()))
	}
	return out
}

func (u *copyUnit) index(e ast.Expr) (int64, bool) {
	if tv := u.src.info.Types[e]; tv.Value != nil {
		return constant.Int64Val(constant.ToInt(tv.Value))
	}
	if id, ok := ast.Unparen(e).(*ast.Ident); ok {
		i, ok := u.constants[u.src.info.Uses[id]]
		return i, ok
	}
	if x, ok := ast.Unparen(e).(*ast.BinaryExpr); ok && (x.Op == token.ADD || x.Op == token.SUB) {
		// such as len(fs)-1-i
		a, ok := u.index(x.X)
		b, other := u.index(x.Y)
		if x.Op == token.SUB {
			b = -b
		}
		return a + b, ok && other
	}
	if u.src.info.Types[e].Value == nil {
		return u.length(e)
	}
	return 0, false
}

// expression returns the function literal that T.M stands for, as in
//
//	slices.SortFunc(times, time.Time.Compare)
//
// where it is func(t, u time.Time) int { return t.Compare(u) }.
func (u *copyUnit) expression(x *ast.SelectorExpr, sel *types.Selection) *ast.FuncLit {
	if sel.Kind() != types.MethodExpr {
		return nil
	}
	if lit := u.src.expressions[x]; lit != nil {
		return lit
	}
	m := sel.Obj().(*types.Func)
	sig := sel.Type().(*types.Signature)
	if len(sel.Index()) != 1 || sig.Variadic() || sig.Results().Len() == 0 || genericReceiver(m) || types.IsInterface(sel.Recv()) {
		return nil
	}
	info, pos := u.src.info, x.Pos()
	typed := func(t types.Type) *ast.Ident {
		id := &ast.Ident{NamePos: pos, Name: "_"}
		info.Types[id] = types.TypeAndValue{Type: t}
		return id
	}
	params, results := &ast.FieldList{Opening: pos, Closing: pos}, &ast.FieldList{Opening: pos, Closing: pos}
	for v := range sig.Results().Variables() {
		results.List = append(results.List, &ast.Field{Type: typed(v.Type())})
	}
	var declared []*types.Var
	var names []ast.Expr
	for i := range sig.Params().Len() {
		v := types.NewParam(pos, u.pkg.pkg, fmt.Sprintf("x%d", i), sig.Params().At(i).Type())
		def, use := &ast.Ident{NamePos: pos, Name: v.Name()}, &ast.Ident{NamePos: pos, Name: v.Name()}
		info.Defs[def], info.Uses[use] = v, v
		info.Types[use] = types.TypeAndValue{Type: v.Type()}
		declared = append(declared, v)
		names = append(names, use)
		params.List = append(params.List, &ast.Field{Names: []*ast.Ident{def}, Type: typed(v.Type())})
	}
	name := &ast.Ident{NamePos: pos, Name: m.Name()}
	info.Uses[name] = m
	method := &ast.SelectorExpr{X: names[0], Sel: name}
	info.Selections[method] = types.NewMethodSet(sel.Recv()).Lookup(m.Pkg(), m.Name())
	info.Types[method] = types.TypeAndValue{Type: m.Signature()}
	call := &ast.CallExpr{Fun: method, Lparen: pos, Args: names[1:], Rparen: pos}
	info.Types[call] = types.TypeAndValue{Type: sig.Results()}
	if sig.Results().Len() == 1 {
		info.Types[call] = types.TypeAndValue{Type: sig.Results().At(0).Type()}
	}
	lit := &ast.FuncLit{
		Type: &ast.FuncType{Func: pos, Params: params, Results: results},
		Body: &ast.BlockStmt{Lbrace: pos, List: []ast.Stmt{&ast.ReturnStmt{Return: pos, Results: []ast.Expr{call}}}, Rbrace: x.End() - 1},
	}
	info.Types[lit] = types.TypeAndValue{Type: types.NewSignatureType(nil, nil, nil, types.NewTuple(declared...), sig.Results(), false)}
	if u.src.expressions == nil {
		u.src.expressions = map[*ast.SelectorExpr]*ast.FuncLit{}
	}
	u.src.expressions[x] = lit
	return lit
}

// method returns x.M as a value. Go evaluates x when it makes the value, and
// copies what x points to if M takes a value.
func (u *copyUnit) method(x *ast.SelectorExpr, sel *types.Selection) *functionValue {
	if v := u.revealedMethod(x, sel); v != nil {
		return v
	}
	m := sel.Obj().(*types.Func)
	if o := u.objectAt(x.X); o != nil {
		return u.objectMethod(o, x, m)
	}
	recv := m.Signature().Recv().Type()
	if part := u.part(partMethod(u.src.info, x)); part != nil && (u.c.generic || !genericReceiver(m)) {
		recv := u.typ(recv, x.Pos())
		c := capture{typ: recv, part: part, expr: func() ast.Expr { return u.c.partPointer(part, x.Pos()) }}
		return &functionValue{code: u.c.declared(m, nil, c.typ, x.Pos()), captures: []capture{c}}
	}
	if types.IsInterface(recv) || len(sel.Index()) != 1 || !u.c.generic && genericReceiver(m) || m.Signature().TypeParams().Len() != 0 {
		return nil
	}
	recv = u.typ(recv, x.Pos())
	if v := u.recordAt(x.X); v != nil && (!isPointerType(recv) || u.c.readsOnly(m)) {
		if out := u.recordMethod(v, m, recv, x.Pos()); out != nil {
			return out
		}
	}
	from := u.typ(u.src.info.TypeOf(x.X), x.Pos())
	c := u.argument(x.X, from)
	switch want, have := isPointerType(recv), isPointerType(from); {
	case want && !have:
		c = u.address(x.X, recv)
	case !want && have:
		inner := c.expr
		c = capture{typ: recv, expr: func() ast.Expr { return u.c.star(inner(), recv, x.Pos()) }}
	}
	return &functionValue{code: u.c.declared(m, nil, c.typ, x.Pos()), captures: []capture{c}}
}

// argument is an ordinary value that a function keeps or gets.
func (u *copyUnit) argument(e ast.Expr, t types.Type) capture {
	if x := u.ready[e]; x != nil {
		return capture{typ: t, expr: func() ast.Expr { return x }}
	}
	e = ast.Unparen(e)
	if p := u.targets[e]; p != nil {
		return u.addressOf(p, e.Pos())
	}
	if part := u.passed(e); part != nil {
		return capture{typ: t, part: part, expr: func() ast.Expr { return u.c.partPointer(part, e.Pos()) }}
	}
	if id, ok := e.(*ast.Ident); ok {
		if _, ok := u.constants[u.src.info.Uses[id]]; ok || u.values[u.src.info.Uses[id]] != nil {
			return capture{typ: t, stable: true, expr: func() ast.Expr { return u.ident(id) }}
		}
		if p := u.pointees[u.src.info.Uses[id]]; p != nil {
			return u.addressOf(p, id.Pos())
		}
		if v, ok := u.src.info.Uses[id].(*types.Var); ok && u.known[v] == nil && u.refs[v] == nil && u.splits[v] == nil && u.around(v) && !u.uses.shared[v] && u.states[v].state == nil && !u.names[v].isField() {
			p := u.variable(v)
			return capture{typ: p.Type(), stable: true, from: p, expr: func() ast.Expr { return u.c.use(p, id.Pos()) }}
		}
	}
	if a, ok := e.(*ast.UnaryExpr); ok && a.Op == token.AND {
		if _, ok := ast.Unparen(a.X).(*ast.Ident); ok {
			return u.address(a.X, u.src.info.TypeOf(e))
		}
	}
	x := u.expr(e)
	return capture{typ: t, expr: func() ast.Expr { return x }}
}

// address is &e. The address of a variable is the same everywhere.
func (u *copyUnit) address(e ast.Expr, t types.Type) capture {
	e = ast.Unparen(e)
	if id, ok := e.(*ast.Ident); ok {
		v := u.src.info.Uses[id]
		if u.states[v].state != nil {
			u.fail(e.Pos(), "the address of "+id.Name+", which a function literal changes")
		}
		if p := u.refs[v]; p != nil {
			return u.captured(p)
		}
		if v, ok := v.(*types.Var); ok && u.around(v) {
			return u.addressOf(u.variable(v), id.Pos())
		}
	}
	x := u.c.unary(token.AND, u.expr(e), t, e.Pos())
	return capture{typ: t, expr: func() ast.Expr { return x }}
}

func (u *copyUnit) addressOf(p *types.Var, pos token.Pos) capture {
	t := types.NewPointer(p.Type())
	return capture{typ: t, stable: true, from: p, ref: true, expr: func() ast.Expr { return u.c.unary(token.AND, u.c.use(p, pos), t, pos) }}
}

// captured reads a variable that nothing assigns again.
func (u *copyUnit) captured(p *types.Var) capture {
	return capture{typ: p.Type(), stable: true, from: p, expr: func() ast.Expr { return u.c.use(p, u.node.Pos()) }}
}

// literal returns a function literal. Go lets it share the variables around it.
// It gets the value of one that does not change while the literal exists, and
// the address of any other.
func (u *copyUnit) literal(lit *ast.FuncLit, held bool) *functionValue {
	key := literalKey{unit: u, lit: lit, held: held}
	var free []freeVar
	seen := map[types.Object]bool{}
	ast.Inspect(lit, func(n ast.Node) bool {
		if x, ok := n.(*ast.IndexExpr); ok && u.elements[x] != nil {
			return false
		}
		id, ok := n.(*ast.Ident)
		if !ok {
			return true
		}
		o, ok := u.src.info.Uses[id].(*types.Var)
		if !ok || seen[o] || within(lit, o.Pos()) || !u.around(o) {
			return true
		}
		seen[o] = true
		if known := u.known[o]; known != nil {
			if u.uses.assigned[o] > 1 {
				u.fail(id.Pos(), "a function literal uses a function variable that is assigned again")
			}
			key.known += known.key() + ";"
			free = append(free, freeVar{from: o, known: known})
		} else if v := u.values[o]; v != nil {
			key.known += fmt.Sprintf("%s=%s;", o.Name(), v.Value.ExactString())
			free = append(free, freeVar{from: o, value: v})
		} else if u.splits[o] != nil {
			free = append(free, freeVar{from: o, split: true})
		} else if u.pointees[o] != nil {
			free = append(free, freeVar{from: o, points: true})
		} else if _, ok := u.constants[o]; ok {
			u.fail(id.Pos(), "a function literal uses the index of a loop over functions")
		} else if ref := u.states[o]; ref.state != nil {
			i := slices.IndexFunc(free, func(f freeVar) bool { return f.state == ref.state })
			if i < 0 {
				i = len(free)
				free = append(free, freeVar{from: ref.from, state: ref.state})
			}
			free[i].fields = append(free[i].fields, o)
		} else if _, ok := u.typ(o.Type(), id.Pos()).Underlying().(*types.Struct); !ok && u.uses.changed[o] && u.refs[o] == nil && !u.direct {
			u.fail(id.Pos(), "a function literal changes "+o.Name()+", which is a result or belongs to a loop or a condition")
		} else if u.refs[o] != nil {
			free = append(free, freeVar{from: o, byRef: true})
		} else {
			u.variable(o)
			free = append(free, freeVar{from: o, byRef: u.uses.shared[o] || held && u.uses.assigned[o] > 1})
		}
		return true
	})
	slices.SortStableFunc(free, func(a, b freeVar) int { return int(a.from.Pos() - b.from.Pos()) })
	code := u.c.literals[key]
	if code == nil {
		sig := u.typ(u.src.info.TypeOf(lit), lit.Pos()).(*types.Signature)
		u.literals++
		code = &functionCode{id: len(u.c.codes) + len(u.c.literals) + 1, src: u.src, decl: u.decl, lit: lit, unit: u, sig: sig, free: free, name: fmt.Sprintf("%s_func%d", u.name, u.literals)}
		u.c.literals[key] = code
	}
	v := &functionValue{code: code}
	for _, f := range free {
		switch {
		case f.value != nil, f.split:
		case f.points:
			v.captures = append(v.captures, u.addressOf(u.pointees[f.from], lit.Pos()))
		case f.known != nil:
			v.captures = append(v.captures, f.known.captures()...)
		case f.state != nil:
			v.captures = append(v.captures, u.stateAddress(stateRef{state: f.state, from: f.from.(*types.Var)}, lit.Pos()))
		case u.refs[f.from] != nil:
			v.captures = append(v.captures, u.captured(u.refs[f.from]))
		case f.byRef:
			v.captures = append(v.captures, u.addressOf(u.variable(f.from.(*types.Var)), lit.Pos()))
		default:
			v.captures = append(v.captures, u.captured(u.variable(f.from.(*types.Var))))
		}
	}
	return v
}

// made returns the function that the call e returns, as WithRegion("x") does.
// Its captures are arguments of the call if the called function only returns a
// literal. Otherwise a copy of the function returns the capture. The result can
// keep the called function and the functions among the arguments, so they are
// held if the result is.
func (u *copyUnit) made(e *ast.CallExpr, held bool) *functionValue {
	target := u.value(e.Fun, held)
	if target == nil || target.code == nil {
		return nil
	}
	if target.code.decl == nil {
		return nil
	}
	if u.direct {
		return u.expandMade(target, e, held)
	}
	pending := len(u.pending)
	inline := func(pos token.Pos, msg string) *functionValue {
		if !u.canHoist(e) {
			u.fail(pos, msg)
		}
		u.pending = u.pending[:pending]
		return u.expandMade(target, e, true)
	}
	cp, args := u.copyFor(target, e, held)
	_, body := cp.source()
	if target.code.sig.Variadic() && !holdsFunctions(target.code.sig.Params().At(target.code.sig.Params().Len()-1).Type()) {
		u.fail(e.Pos(), "a variadic function that returns a function")
	}
	last, ok := body.List[len(body.List)-1].(*ast.ReturnStmt)
	if !ok || len(last.Results) != 1 {
		u.fail(e.Pos(), "a call of a function that does not end by returning one function")
	}
	if cp.result == nil {
		if cp.started {
			u.fail(e.Pos(), "a function that returns a function calls itself")
		}
		cp.started = true
		later := cp.unit.parameterSite(body)
		before := cp.unit.block(body.List[:len(body.List)-1])
		before = append(later(), before...)
		cp.unit.roots = last.Results
		cp.result = cp.unit.mustValue(last.Results[0], false)
		before = append(before, cp.unit.take()...)
		if len(before) != 0 {
			if len(cp.result.captures) != 1 && u.canHoist(e) {
				delete(u.c.copies, cp.key)
				return inline(last.Pos(), "")
			}
			if len(cp.result.captures) != 1 {
				u.fail(last.Pos(), "a function that does more than return a function, which keeps several values or none")
			}
			kept := cp.result.captures[0]
			if kept.ref {
				delete(u.c.copies, cp.key)
				return inline(last.Pos(), keepsVariable)
			}
			result := types.NewVar(token.NoPos, cp.unit.pkg.pkg, "", kept.typ)
			cp.results = []*types.Var{result}
			cp.fn = types.NewFunc(cp.fn.Pos(), cp.unit.pkg.pkg, cp.fn.Name(), types.NewSignatureType(nil, nil, nil, types.NewTuple(cp.params...), types.NewTuple(result), false))
			ret := &ast.ReturnStmt{Return: last.Return, Results: []ast.Expr{kept.expr()}}
			cp.declare(&ast.BlockStmt{Lbrace: body.Lbrace, List: append(before, ret), Rbrace: body.Rbrace})
			cp.returnsKept = true
		}
		cp.done = true
	}
	v := &functionValue{code: cp.result.code}
	if cp.returnsKept {
		fn := u.c.use(cp.fn, e.Fun.Pos())
		call := &ast.CallExpr{Fun: fn, Lparen: e.Lparen, Args: args, Rparen: e.Rparen}
		t := cp.results[0].Type()
		u.c.info.Types[call] = types.TypeAndValue{Type: t}
		v.captures = []capture{{typ: t, expr: func() ast.Expr { return call }}}
		return v
	}
	used, order := map[int]bool{}, -1
	for _, c := range cp.result.captures {
		if c.stable && c.from == nil {
			v.captures = append(v.captures, c) // a constant
			continue
		}
		i := slices.Index(cp.params, c.from)
		if i < 0 || c.ref {
			return inline(e.Pos(), keepsVariable)
		}
		x := capture{typ: c.typ, expr: func() ast.Expr { return args[i] }}
		if again := u.repeatable(args[i]); again != nil {
			x = *again
			if !types.Identical(x.typ, c.typ) {
				// Go converts the argument, such as nil or a value for an interface.
				x.typ, x.from = c.typ, nil
			}
		} else if used[i] || i < order {
			return inline(e.Pos(), "a function that keeps a value twice or in another order")
		} else {
			order = i
		}
		used[i] = true
		v.captures = append(v.captures, x)
	}
	for i, a := range args {
		if !used[i] && u.repeatable(a) == nil {
			return inline(a.Pos(), "a function that does not keep the result of this expression")
		}
	}
	return v
}

// repeatable returns a stable capture for an argument in the copy that has no
// effects, or nil.
func (u *copyUnit) repeatable(e ast.Expr) *capture {
	tv := u.c.info.Types[e]
	if tv.Value != nil {
		return &capture{typ: tv.Type, stable: true, expr: func() ast.Expr { return u.c.constant(tv.Value, tv.Type, e.Pos()) }}
	}
	switch x := e.(type) {
	case *ast.Ident:
		if p, ok := u.c.info.Uses[x].(*types.Var); ok && u.owns(p) && !u.uses.shared[u.origin[p]] {
			c := u.captured(p)
			return &c
		}
		if tv.IsNil() {
			o := u.c.info.Uses[x]
			return &capture{typ: tv.Type, stable: true, expr: func() ast.Expr {
				n := u.c.use(o, x.Pos())
				u.c.info.Types[n] = tv
				return n
			}}
		}
	case *ast.UnaryExpr:
		if id, ok := x.X.(*ast.Ident); ok && x.Op == token.AND {
			if p, ok := u.c.info.Uses[id].(*types.Var); ok && u.owns(p) {
				c := u.addressOf(p, x.Pos())
				return &c
			}
		}
	}
	return nil
}

func (u *copyUnit) listVariable(e ast.Expr) *functionVar {
	if known := u.holds(e); known != nil && known.list && !known.mapped {
		return known
	}
	return nil
}

// elementAt returns the element of the list that x selects, or nil if that
// depends on the run.
func (u *copyUnit) elementAt(known *functionVar, x *ast.IndexExpr) *functionValue {
	if id, ok := ast.Unparen(x.Index).(*ast.Ident); ok {
		if p := u.positions[u.src.info.Uses[id]]; p != nil {
			if p.in(u, known) {
				return known.elements[p.at]
			}
			return nil
		}
	}
	i, ok := u.index(x.Index)
	if !ok || i < 0 || i >= int64(len(known.elements)) {
		return nil
	}
	for j := range i + 1 {
		if known.guard(int(j)) != nil {
			return nil
		}
	}
	return known.elements[i]
}

// list returns the functions that the slice e always has, or nil.
func (u *copyUnit) list(e ast.Expr) *functionVar {
	info := u.src.info
	switch x := ast.Unparen(e).(type) {
	case *ast.Ident:
		if _, ok := info.Uses[x].(*types.Nil); ok {
			return &functionVar{list: true, null: true}
		}
		return u.listVariable(x)
	case *ast.SelectorExpr:
		return u.listVariable(x)
	case *ast.CompositeLit:
		if t := info.TypeOf(x); !isFunctionList(t) && !isStructList(t) {
			return nil
		}
		out := &functionVar{list: true}
		for _, el := range x.Elts {
			if _, ok := el.(*ast.KeyValueExpr); ok {
				return nil
			}
			out.elements = append(out.elements, u.mustValue(el, true))
		}
		return out
	case *ast.CallExpr:
		if info.Types[x.Fun].IsType() {
			return u.list(x.Args[0])
		}
		if l := u.returnedList(x); l != nil {
			return l
		}
		id, ok := ast.Unparen(x.Fun).(*ast.Ident)
		if t := info.TypeOf(x); !ok || !isFunctionList(t) && !isStructList(t) {
			return nil
		}
		if b, ok := info.Uses[id].(*types.Builtin); !ok || b.Name() != "append" {
			return nil
		}
		from := u.list(x.Args[0])
		if from == nil {
			return nil
		}
		return u.joined(from, u.appended(x), x)
	}
	return nil
}
