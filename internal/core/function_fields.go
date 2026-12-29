package core

import (
	"fmt"
	"go/ast"
	"go/constant"
	"go/token"
	"go/types"
	"slices"
)

// A struct can hold a function in a field, as in
//
//	type Option struct{ apply func(*Box) }
//	func WithLow(x float64) Option { return Option{apply: func(b *Box) { b.Low = x }} }
//
// The copy has no such struct. It keeps the value of each field instead, and
// what a function in a field keeps. A functionValue whose code has a record
// stands for the struct, and its captures are those of the fields in order.
//
// This works only for a struct that nothing changes after it is made. Any other
// struct stays as it is, and lowering then refuses code that needs the function.

// recordField is a field of such a struct, in the order that Go evaluates them.
type recordField struct {
	field *types.Var
	known *functionVar // the functions in the field, or nil for any other value
	fixed *capture     // the value that every such struct has, which is no capture
	from  int          // its first capture
	n     int
}

// isFunctionStruct reports whether a field of t has a function or a list of them.
func isFunctionStruct(t types.Type) bool {
	if t == nil {
		return false
	}
	if _, param := types.Unalias(t).(*types.TypeParam); param {
		return false
	}
	s, ok := t.Underlying().(*types.Struct)
	if !ok {
		return false
	}
	for f := range s.Fields() {
		if holdsFunctions(f.Type()) {
			return true
		}
	}
	return false
}

func isStructList(t types.Type) bool {
	if t == nil {
		return false
	}
	s, ok := t.Underlying().(*types.Slice)
	return ok && isFunctionStruct(s.Elem())
}

// followed returns the known functions that e holds in structs, or nil. The type
// of e is a struct with functions, or a list of such structs.
func (u *copyUnit) followed(e ast.Expr, held bool) (out *functionVar) {
	u.attempt(func() (ast.Expr, []ast.Expr, *types.Signature) {
		if isStructList(u.src.info.TypeOf(e)) {
			out = u.list(e)
		} else if v := u.value(e, held); v != nil {
			out = &functionVar{elements: []*functionValue{v}}
		}
		if out == nil {
			panic(copyError{pos: e.Pos(), msg: "a struct that Vergo does not follow"})
		}
		return nil, nil, nil
	})
	return out
}

// onlyReads reports whether the declaration around this copy only reads fields
// of o, calls its methods or passes o on, so that the copy needs no such variable.
func (u *copyUnit) onlyReads(o types.Object) bool {
	if o == nil || u.uses.shared[o] {
		return false
	}
	info, ok := u.src.info, true
	assigned := u.uses.assigned[o]
	grows := map[*ast.Ident]bool{} // on the left of xs = append(xs, x)
	ast.Inspect(u.decl, func(n ast.Node) bool {
		if x, is := n.(*ast.AssignStmt); is && x.Tok == token.ASSIGN && len(x.Lhs) == 1 && len(x.Rhs) == 1 {
			if id, is := ast.Unparen(x.Lhs[0]).(*ast.Ident); is && info.Uses[id] == o && selfAppend(info, id, x.Rhs[0]) != nil {
				grows[id] = true
				assigned--
			}
		}
		return true
	})
	if assigned != 1 || len(grows) != 0 && u.uses.captured[o] {
		return false
	}
	named := func(e ast.Expr) bool {
		id, is := ast.Unparen(e).(*ast.Ident)
		return is && info.Uses[id] == o
	}
	read := map[*ast.Ident]bool{}
	mark := func(list ...ast.Expr) {
		for _, e := range list {
			if named(e) {
				read[ast.Unparen(e).(*ast.Ident)] = true
			}
		}
	}
	// The copy has no memory for the elements of a list of structs, so nothing can
	// write to a part of one or keep its address.
	changed := func(list ...ast.Expr) {
		for _, e := range list {
			ok = ok && !named(listOf(info, e))
		}
	}
	ast.Inspect(u.decl, func(n ast.Node) bool {
		switch x := n.(type) {
		case *ast.UnaryExpr:
			if x.Op == token.AND {
				changed(x.X)
			}
		case *ast.IncDecStmt:
			changed(x.X)
		case *ast.SelectorExpr:
			sel := info.Selections[x]
			reads := false // Its method does not change what it is about.
			if sel != nil && sel.Kind() == types.MethodVal {
				m := sel.Obj().(*types.Func)
				if reads = !isPointerType(m.Signature().Recv().Type()) || u.c.readsOnly(m); !reads {
					changed(x.X)
				}
			}
			if sel == nil || len(sel.Index()) != 1 {
				break
			}
			if _, method := sel.Obj().(*types.Func); !method || reads {
				mark(x.X)
			}
		case *ast.IndexExpr:
			mark(x.X)
		case *ast.RangeStmt:
			mark(x.X)
			changed(x.Key, x.Value)
		case *ast.CallExpr:
			mark(x.Args...)
		case *ast.CompositeLit:
			mark(x.Elts...)
		case *ast.ReturnStmt:
			mark(x.Results...)
		case *ast.AssignStmt:
			mark(x.Rhs...)
			changed(x.Lhs...)
		case *ast.BinaryExpr:
			// A receiver such as r in r == nil.
			if (x.Op == token.EQL || x.Op == token.NEQ) && isPointerType(o.Type()) {
				if info.Types[x.Y].IsNil() {
					mark(x.X)
				} else if info.Types[x.X].IsNil() {
					mark(x.Y)
				}
			}
		case *ast.Ident:
			ok = ok && (info.Uses[x] != o || read[x] || grows[x])
		}
		return ok
	})
	return ok
}

// listOf returns what holds the list of structs with functions that has e in one
// of its elements: a variable, or the variable of a struct with the list in a
// field. It returns nil if e is no part of such an element.
func listOf(info *types.Info, e ast.Expr) ast.Expr {
	var list ast.Expr
	for {
		switch x := e.(type) {
		case *ast.ParenExpr:
			e = x.X
		case *ast.SelectorExpr:
			if sel := info.Selections[x]; sel == nil || sel.Kind() != types.FieldVal || sel.Indirect() {
				return list
			}
			e = x.X
		case *ast.IndexExpr:
			if !isStructList(info.TypeOf(x.X)) {
				return list
			}
			e, list = x.X, x.X
		default:
			if list != nil {
				return e
			}
			return nil
		}
	}
}

// record returns the struct that a composite literal makes. See value for held.
func (u *copyUnit) record(x *ast.CompositeLit, held bool) *functionValue {
	return u.recordOf(u.src.info.TypeOf(x), x.Elts, x.Pos(), held)
}

// recordOf returns a struct of type t with these fields. The others are zero.
func (u *copyUnit) recordOf(t types.Type, elements []ast.Expr, pos token.Pos, held bool) *functionValue {
	t = u.typ(t, pos)
	s, ok := t.Underlying().(*types.Struct)
	if !ok || !isFunctionStruct(t) {
		return nil
	}
	v := &functionValue{}
	key := "struct|" + u.c.typeKey(t)
	var fields []recordField
	var free []freeVar
	add := func(f *types.Var, e ast.Expr) {
		field := recordField{field: f, from: len(v.captures)}
		if holdsFunctions(f.Type()) {
			switch {
			case e == nil && isFunctionList(f.Type()):
				field.known = &functionVar{list: true, null: true}
			case e == nil:
				field.known = &functionVar{elements: []*functionValue{{}}}
			case isFunctionList(f.Type()):
				field.known = u.mustList(e)
			default:
				field.known = &functionVar{elements: []*functionValue{u.mustValue(e, held)}}
			}
			key += fmt.Sprintf("|%s=%s", f.Name(), field.known.key())
			v.captures = append(v.captures, field.known.captures()...)
			free = append(free, freeVar{from: f, known: field.known})
		} else if e == nil {
			value := u.c.zero(f.Type(), pos)
			field.fixed = &value
			key += "|" + f.Name() + ":zero"
		} else if tv := u.src.info.Types[e]; tv.Value != nil && !types.IsInterface(f.Type()) {
			t := u.typ(f.Type(), e.Pos())
			field.fixed = &capture{typ: t, stable: true, expr: func() ast.Expr { return u.c.constant(tv.Value, t, e.Pos()) }}
			key += "|" + f.Name() + ":" + tv.Value.ExactString()
		} else {
			key += "|" + f.Name()
			v.captures = append(v.captures, u.argument(e, u.typ(f.Type(), e.Pos())))
		}
		field.n = len(v.captures) - field.from
		fields = append(fields, field)
	}
	set := map[*types.Var]bool{}
	for i, e := range elements {
		f := s.Field(min(i, s.NumFields()-1))
		if pair, ok := e.(*ast.KeyValueExpr); ok {
			name := pair.Key.(*ast.Ident).Name
			j := slices.IndexFunc(slices.Collect(s.Fields()), func(f *types.Var) bool { return f.Name() == name })
			f, e = s.Field(j), pair.Value
		}
		set[f] = true
		add(f, e)
	}
	for f := range s.Fields() {
		if !set[f] {
			add(f, nil)
		}
	}
	code := u.c.codes[key]
	if code == nil {
		code = &functionCode{id: len(u.c.codes) + len(u.c.literals) + 1, name: "struct", record: fields, free: free}
		u.c.codes[key] = code
	}
	v.code = code
	return v
}

// field returns the functions in the field f of the struct v, or its value.
func (v *functionValue) field(name string) (*functionVar, *capture) {
	for _, f := range v.code.record {
		if f.field.Name() != name {
			continue
		}
		if f.fixed != nil {
			return nil, f.fixed
		}
		if f.known == nil {
			return nil, &v.captures[f.from]
		}
		i := f.from
		return f.known.rebuild(func(capture) capture {
			i++
			return v.captures[i-1]
		}), nil
	}
	return nil, nil
}

// recordAt returns the struct that e names, or nil.
func (u *copyUnit) recordAt(e ast.Expr) *functionValue {
	var v *functionValue
	switch x := ast.Unparen(e).(type) {
	case *ast.Ident:
		if known := u.holds(x); known != nil && !known.list {
			v = known.elements[0]
		}
	case *ast.SelectorExpr:
		if known := u.holds(x); known != nil && !known.list {
			v = known.elements[0]
		}
	case *ast.IndexExpr:
		if known := u.listVariable(x.X); known != nil {
			v = u.elementAt(known, x)
		} else {
			v = u.entryAt(x)
		}
	}
	if v == nil || v.code == nil || v.code.record == nil {
		return nil
	}
	return v
}

// functionField returns the functions in the field that x reads, or nil.
func (u *copyUnit) functionField(x *ast.SelectorExpr) *functionVar {
	if o := u.objectAt(x.X); o != nil {
		return o.functions[x.Sel.Name]
	}
	if u.src.info.Selections[x] == nil {
		return nil
	}
	if v := u.recordAt(x.X); v != nil {
		known, _ := v.field(x.Sel.Name)
		return known
	}
	return nil
}

// valueField copies x if it reads a field without functions.
func (u *copyUnit) valueField(x *ast.SelectorExpr) ast.Expr {
	if u.src.info.Selections[x] == nil {
		return nil
	}
	if e := u.objectField(x); e != nil {
		return e
	}
	if v := u.recordAt(x.X); v != nil {
		if _, c := v.field(x.Sel.Name); c != nil {
			if !c.stable {
				u.fail(x.Pos(), "a field of a struct with functions is used in a way that Vergo does not follow")
			}
			return c.expr()
		}
	}
	return nil
}

// zero is the value of a field that a literal leaves out.
func (c *copier) zero(t types.Type, pos token.Pos) capture {
	return capture{typ: t, stable: true, expr: func() ast.Expr {
		switch x := t.Underlying().(type) {
		case *types.Struct, *types.Array:
			e := &ast.CompositeLit{Lbrace: pos, Rbrace: pos}
			c.info.Types[e] = types.TypeAndValue{Type: t}
			return e
		case *types.Basic:
			switch {
			case x.Info()&types.IsBoolean != 0:
				return c.constant(constant.MakeBool(false), t, pos)
			case x.Info()&types.IsString != 0:
				return c.constant(constant.MakeString(""), t, pos)
			case x.Info()&types.IsNumeric != 0:
				return c.constant(constant.MakeInt64(0), t, pos)
			}
		}
		return c.null(t, pos)
	}}
}

func (c *copier) null(t types.Type, pos token.Pos) ast.Expr {
	e := c.use(types.Universe.Lookup("nil"), pos)
	tv := c.template("b == nil").operand
	tv.Type = t
	c.info.Types[e] = tv
	return e
}

// followsStruct reports whether o can be a struct with functions, or a list of
// them, that the copy keeps in parts.
func (u *copyUnit) followsStruct(o *types.Var) bool {
	return (isFunctionStruct(o.Type()) || isStructList(o.Type())) && u.around(o) && u.onlyReads(o)
}

// adds reports whether the code does more with its parameter o than onlyReads
// allows.
func (u *copyUnit) adds(code *functionCode, o types.Object) bool {
	if code.src == nil {
		return true
	}
	n := &copyUnit{c: u.c, src: code.src, decl: code.decl, uses: code.src.variableUses(code.decl)}
	return !n.onlyReads(o)
}

// rangesOver reports whether the loop variable of x can be a struct in parts.
func (u *copyUnit) rangesOver(x *ast.RangeStmt) bool {
	element := x.Value
	if _, _, values := listIterator(u.src.info, x); values {
		element = x.Key
	}
	if element == nil || isFunctionList(u.src.info.TypeOf(x.X)) {
		return true
	}
	id, ok := element.(*ast.Ident)
	if !ok {
		return false
	}
	o := u.src.info.Defs[id]
	return id.Name == "_" || o != nil && (isFunctionType(o.Type()) || u.onlyReads(o))
}

// madeByLiteral reports whether the call e returns a function literal.
func (u *copyUnit) madeByLiteral(e *ast.CallExpr) bool {
	f := staticFunction(u.src.info, callee(e))
	return f != nil && u.onlyReturnsLiteral(f)
}

// recordMethod returns the method m of the struct v. Its code gets the parts of
// v in place of the receiver. It returns nil if m needs the whole struct.
func (u *copyUnit) recordMethod(v *functionValue, m *types.Func, recv types.Type, pos token.Pos) *functionValue {
	code := u.c.declared(m, nil, recv, pos)
	if code.decl == nil {
		return nil
	}
	known := &functionVar{elements: []*functionValue{v}}
	key := fmt.Sprintf("method|%d|%s", code.id, known.key())
	parts := u.c.codes[key]
	if parts == nil {
		n := *code
		n.id, n.fn, n.recv, n.parts = len(u.c.codes)+len(u.c.literals)+1, nil, nil, true
		if name := parameterNames(code).recv; name != nil {
			from := code.src.info.Defs[name]
			if u.adds(code, from) {
				return nil
			}
			n.free = []freeVar{{from: from, known: known}}
		}
		parts = &n
		u.c.codes[key] = parts
	}
	if len(parts.free) == 0 {
		return &functionValue{code: parts}
	}
	return &functionValue{code: parts, captures: v.captures}
}
