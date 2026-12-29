package core

import (
	"fmt"
	"go/ast"
	"go/token"
	"go/types"
	"slices"
)

// Methods can add functions to a struct, as in
//
//	c := NewChain()
//	c.Use(trim)
//	c.Handle("size", size)
//	return c.Run(x)
//
// The copy has no such struct. It has a variable for each ordinary field, and
// knows the functions in the others. A method that changes the struct goes where
// the call is, see inline.go. A method that only reads it is a function that gets
// what is in the fields.
//
// This is right only while the variable is the one way to reach the struct. So
// the code can select its fields and call its methods, and nothing else.

const unfollowedUse = "a function is used in a way that Vergo does not follow: "

type functionObject struct {
	typ       types.Type
	site      *variableSite
	functions map[string]*functionVar
	values    map[string]*types.Var
	version   int // counts the changes of functions
}

// objectType returns the struct with functions that t is or points to, or nil.
func objectType(t types.Type) *types.Named {
	if t == nil {
		return nil
	}
	if ptr, ok := types.Unalias(t).(*types.Pointer); ok {
		t = ptr.Elem()
	}
	named, ok := types.Unalias(t).(*types.Named)
	if !ok || named.TypeArgs().Len() != 0 {
		return nil
	}
	s, ok := named.Underlying().(*types.Struct)
	if !ok || !slices.ContainsFunc(slices.Collect(s.Fields()), func(f *types.Var) bool { return holdsTable(f.Type()) }) {
		return nil
	}
	return named
}

// objectAt returns the struct that e is or points to, if the copy keeps it in
// variables.
func (u *copyUnit) objectAt(e ast.Expr) *functionObject {
	switch x := ast.Unparen(e).(type) {
	case *ast.Ident:
		return u.objects[u.src.info.Uses[x]]
	case *ast.StarExpr:
		return u.objectAt(x.X)
	case *ast.CallExpr, *ast.UnaryExpr:
		return u.chained[x]
	}
	return nil
}

// fluentMethod returns the method that e calls if it returns its receiver, as in
// c.Use(trim).Use(lower), or nil.
func (t *sourceTable) fluentMethod(info *types.Info, e *ast.CallExpr) *types.Func {
	fun, ok := ast.Unparen(e.Fun).(*ast.SelectorExpr)
	if !ok {
		return nil
	}
	sel := info.Selections[fun]
	if sel == nil || sel.Kind() != types.MethodVal || len(sel.Index()) != 1 {
		return nil
	}
	if m := sel.Obj().(*types.Func); t.isFluent(m) {
		return m
	}
	return nil
}

func (t *sourceTable) isFluent(m *types.Func) bool {
	sig := m.Signature()
	if sig.Results().Len() != 1 || !isPointerType(sig.Recv().Type()) || !types.Identical(sig.Recv().Type(), sig.Results().At(0).Type()) || objectType(sig.Recv().Type()) == nil {
		return false
	}
	src, decl := t.declaration(m)
	if decl == nil || len(decl.Body.List) == 0 || returnsEarly(decl.Body) {
		return false
	}
	last, ok := decl.Body.List[len(decl.Body.List)-1].(*ast.ReturnStmt)
	if !ok || len(last.Results) != 1 {
		return false
	}
	name := parameterNames(&functionCode{decl: decl}).recv
	id, ok := ast.Unparen(last.Results[0]).(*ast.Ident)
	return ok && name != nil && src.info.Uses[id] == src.info.Defs[name]
}

// chain copies the calls in s of methods that return their receiver, if s uses
// that result. They run before s.
func (u *copyUnit) chain(s ast.Stmt) []ast.Stmt {
	if x, ok := s.(*ast.IfStmt); ok && x.Init != nil {
		return nil
	}
	info := u.src.info
	var calls []*ast.CallExpr
	for _, root := range u.roots {
		ast.Inspect(root, func(n ast.Node) bool {
			if x, ok := n.(*ast.SelectorExpr); ok {
				if c, ok := ast.Unparen(x.X).(*ast.CallExpr); ok && u.c.table.fluentMethod(info, c) != nil {
					calls = append(calls, c)
					return false // The copy of c starts with the calls inside it.
				}
			}
			_, lit := n.(*ast.FuncLit)
			return !lit
		})
	}
	var out []ast.Stmt
	for _, c := range calls {
		from := ast.Unparen(c.Fun).(*ast.SelectorExpr).X
		for {
			x, ok := ast.Unparen(from).(*ast.CallExpr)
			if !ok || u.c.table.fluentMethod(info, x) == nil {
				break
			}
			from = ast.Unparen(x.Fun).(*ast.SelectorExpr).X
		}
		o := u.objectAt(from)
		if o == nil {
			continue // It makes the struct, see newObject.
		}
		if !u.canHoist(c) {
			u.fail(c.Pos(), "a call that changes a struct with functions, in a statement that Vergo does not follow")
		}
		out = append(out, u.stmt(&ast.ExprStmt{X: c})...)
		u.chained[c] = o
	}
	return out
}

// objectUse is what a check of the code that uses a struct found.
type objectUse struct {
	table   *sourceTable
	seen    map[*types.Func]bool
	touches bool // It uses a field with functions.
}

// follows reports whether the declaration uses o only in ways that a copy can
// have without the struct. If made is set, it can also return o at its end.
func (c *objectUse) follows(src *packageSource, decl *ast.FuncDecl, o *types.Var, made bool) bool {
	info, ok := src.info, true
	allowed := map[*ast.Ident]bool{}
	named := func(e ast.Expr) *ast.Ident {
		e = ast.Unparen(e)
		if s, star := e.(*ast.StarExpr); star {
			e = ast.Unparen(s.X)
		}
		for {
			x, is := e.(*ast.CallExpr)
			if !is || c.table.fluentMethod(info, x) == nil {
				break
			}
			e = ast.Unparen(ast.Unparen(x.Fun).(*ast.SelectorExpr).X)
		}
		if id, is := e.(*ast.Ident); is && info.Uses[id] == o {
			return id
		}
		return nil
	}
	if made {
		last, is := decl.Body.List[len(decl.Body.List)-1].(*ast.ReturnStmt)
		if is && len(last.Results) == 1 {
			e := ast.Unparen(last.Results[0])
			if a, is := e.(*ast.UnaryExpr); is && a.Op == token.AND && !isPointerType(o.Type()) {
				e = a.X
			}
			if id := named(e); id != nil {
				allowed[id] = true
			}
		}
	}
	chained := map[ast.Expr]bool{} // calls that return o, where the code does not keep it
	// The copy has no memory for the elements of a list of structs, so nothing can
	// write to a part of one or keep its address, as in onlyReads.
	changed := func(list ...ast.Expr) {
		for _, e := range list {
			e = listOf(info, e)
			for e != nil {
				sel, is := ast.Unparen(e).(*ast.SelectorExpr)
				if !is {
					ok = ok && named(e) == nil
					break
				}
				e = sel.X
			}
		}
	}
	ast.Inspect(decl.Body, func(n ast.Node) bool {
		switch x := n.(type) {
		case *ast.UnaryExpr:
			if x.Op == token.AND {
				changed(x.X)
			}
		case *ast.IncDecStmt:
			changed(x.X)
		case *ast.AssignStmt:
			changed(x.Lhs...)
		case *ast.RangeStmt:
			changed(x.Key, x.Value)
		case *ast.ExprStmt:
			chained[ast.Unparen(x.X)] = true
		case *ast.FuncLit:
			ast.Inspect(x, func(n ast.Node) bool {
				if id, is := n.(*ast.Ident); is && info.Uses[id] == o {
					ok = false
				}
				return ok
			})
			return false
		case *ast.CallExpr:
			fun, is := ast.Unparen(x.Fun).(*ast.SelectorExpr)
			if !is || named(fun.X) == nil {
				break
			}
			sel := info.Selections[fun]
			if sel == nil || sel.Kind() != types.MethodVal || len(sel.Index()) != 1 {
				break
			}
			m := sel.Obj().(*types.Func)
			if c.table.isFluent(m) && !chained[x] {
				ok = false
			}
			if c.method(m) {
				allowed[named(fun.X)] = true
			}
		case *ast.SelectorExpr:
			chained[ast.Unparen(x.X)] = true
			id, sel := named(x.X), info.Selections[x]
			if sel != nil && sel.Kind() == types.MethodVal && isPointerType(sel.Obj().(*types.Func).Signature().Recv().Type()) {
				changed(x.X)
			}
			if id == nil || sel == nil || sel.Kind() != types.FieldVal || len(sel.Index()) != 1 {
				break
			}
			allowed[id] = true
			c.touches = c.touches || holdsTable(sel.Obj().Type())
		case *ast.BinaryExpr:
			if (x.Op == token.EQL || x.Op == token.NEQ) && isPointerType(o.Type()) && (info.Types[x.X].IsNil() || info.Types[x.Y].IsNil()) {
				for _, e := range []ast.Expr{x.X, x.Y} {
					if id := named(e); id != nil {
						allowed[id] = true
					}
				}
			}
		case *ast.Ident:
			ok = ok && (info.Uses[x] != o || allowed[x])
		}
		return ok
	})
	return ok
}

// method is follows for the receiver of m.
func (c *objectUse) method(m *types.Func) bool {
	if c.seen[m] {
		return true
	}
	c.seen[m] = true
	src, decl := c.table.declaration(m)
	if decl == nil || len(typeParameters(m)) != 0 {
		return false
	}
	name := parameterNames(&functionCode{decl: decl}).recv
	if name == nil {
		return true
	}
	o, ok := src.info.Defs[name].(*types.Var)
	return !ok || c.follows(src, decl, o, c.table.isFluent(m))
}

// followsObject reports whether the copy can keep the variable o, which gets the
// value of e, in parts. Without a value it is zero.
func (u *copyUnit) followsObject(o *types.Var, e ast.Expr) bool {
	if objectType(o.Type()) == nil || !u.around(o) || u.uses.captured[o] || len(u.subst) != 0 || u.states[o].state != nil {
		return false
	}
	if e != nil && !u.makes(e) || e == nil && isPointerType(o.Type()) {
		return false
	}
	c := &objectUse{table: u.c.table, seen: map[*types.Func]bool{}}
	return c.follows(u.src, u.decl, o, u.constructs) && (c.touches || u.constructs)
}

// makes reports whether e is a new struct with functions.
func (u *copyUnit) makes(e ast.Expr) bool {
	return makesObject(u.c.table, u.pkg.pkg, u.src.info, e, 0)
}

func makesObject(t *sourceTable, pkg *types.Package, info *types.Info, e ast.Expr, depth int) bool {
	e = ast.Unparen(e)
	if objectType(info.TypeOf(e)) == nil || depth > 4 {
		return false
	}
	if a, ok := e.(*ast.UnaryExpr); ok && a.Op == token.AND {
		e = ast.Unparen(a.X)
	}
	switch x := e.(type) {
	case *ast.CompositeLit:
		return true
	case *ast.CallExpr:
		if builtinName(info, x) == "new" {
			return info.Types[x.Args[0]].IsType()
		}
		if t.fluentMethod(info, x) != nil {
			from := ast.Unparen(x.Fun).(*ast.SelectorExpr).X
			use := &objectUse{table: t, seen: map[*types.Func]bool{}}
			return makesObject(t, pkg, info, from, depth) && use.method(t.fluentMethod(info, x))
		}
		f := staticFunction(info, callee(x))
		if f == nil || f.Signature().Recv() != nil || !sameModule(pkg, f.Pkg()) || len(typeParameters(f)) != 0 {
			return false
		}
		src, decl := t.declaration(f)
		if decl == nil || len(decl.Body.List) == 0 {
			return false
		}
		last, ok := decl.Body.List[len(decl.Body.List)-1].(*ast.ReturnStmt)
		if !ok || len(last.Results) != 1 || returnsEarly(decl.Body) {
			return false
		}
		result := ast.Unparen(last.Results[0])
		if a, ok := result.(*ast.UnaryExpr); ok && a.Op == token.AND {
			result = ast.Unparen(a.X)
		}
		if id, ok := result.(*ast.Ident); ok {
			o, ok := src.info.Uses[id].(*types.Var)
			if !ok {
				return false
			}
			from, declared := declaredAs(src.info, decl.Body, o)
			use := &objectUse{table: t, seen: map[*types.Func]bool{}}
			return declared && (from == nil && !isPointerType(o.Type()) || from != nil && makesObject(t, pkg, src.info, from, depth+1)) && use.follows(src, decl, o, true)
		}
		return makesObject(t, pkg, src.info, last.Results[0], depth+1)
	}
	return false
}

// returnsEarly reports whether body has a return statement before its last one.
func returnsEarly(body *ast.BlockStmt) bool {
	found := false
	for _, s := range body.List[:len(body.List)-1] {
		ast.Inspect(s, func(n ast.Node) bool {
			_, lit := n.(*ast.FuncLit)
			_, ret := n.(*ast.ReturnStmt)
			found = found || ret
			return !lit
		})
	}
	return found
}

// declaredAs returns the value in the declaration of o, or nil if it has none.
// The declaration has to be a statement of body itself.
func declaredAs(info *types.Info, body *ast.BlockStmt, o *types.Var) (ast.Expr, bool) {
	for _, s := range body.List {
		switch x := s.(type) {
		case *ast.AssignStmt:
			if id, ok := x.Lhs[0].(*ast.Ident); ok && x.Tok == token.DEFINE && len(x.Lhs) == 1 && info.Defs[id] == o {
				return x.Rhs[0], true
			}
		case *ast.DeclStmt:
			for _, s := range x.Decl.(*ast.GenDecl).Specs {
				if v, ok := s.(*ast.ValueSpec); ok && len(v.Names) == 1 && info.Defs[v.Names[0]] == o {
					if len(v.Values) == 0 {
						return nil, true
					}
					return v.Values[0], true
				}
			}
		}
	}
	return nil, false
}

// newObject declares the parts of the struct that e makes. Without e it is zero
// and has the type t.
func (u *copyUnit) newObject(e ast.Expr, t types.Type, pos token.Pos) (*functionObject, []ast.Stmt) {
	info := u.src.info
	var elements []ast.Expr
	if e != nil {
		e = ast.Unparen(e)
		if a, ok := e.(*ast.UnaryExpr); ok {
			e = ast.Unparen(a.X)
		}
		switch x := e.(type) {
		case *ast.Ident:
			if o := u.objectAt(x); o != nil {
				return o, nil
			}
			u.fail(pos, "a struct with functions that Vergo does not follow")
		case *ast.CallExpr:
			if builtinName(info, x) == "new" {
				break
			}
			if u.c.table.fluentMethod(info, x) != nil {
				for _, a := range x.Args {
					if !u.pure(a, true) {
						u.fail(a.Pos(), "a call that changes a struct with functions, in a statement that Vergo does not follow")
					}
				}
				from := ast.Unparen(ast.Unparen(x.Fun).(*ast.SelectorExpr).X)
				o, out := u.newObject(from, t, pos)
				u.chained[from], u.roots = o, []ast.Expr{x}
				more, _ := u.expand(u.value(x.Fun, false), x, nil)
				return o, slices.Concat(out, u.take(), more)
			}
			target := u.value(x.Fun, false)
			n, out := u.enter(target, x, true)
			n.constructs = true
			_, body := n.source()
			last := body.List[len(body.List)-1].(*ast.ReturnStmt)
			before := n.whole(&ast.BlockStmt{Lbrace: body.Lbrace, List: body.List[:len(body.List)-1], Rbrace: body.Rbrace})
			n.roots = last.Results
			o, more := n.newObject(last.Results[0], t, last.Pos())
			if len(n.gives) != 0 {
				u.fail(pos, "a strings.Builder passed to a function that returns a struct with functions")
			}
			out = slices.Concat(u.take(), out, before.List, n.take(), more)
			return o, out
		case *ast.CompositeLit:
			elements = x.Elts
		}
	}
	named := objectType(t)
	s := named.Underlying().(*types.Struct)
	o := &functionObject{typ: named, site: u.declaredHere(pos), functions: map[string]*functionVar{}, values: map[string]*types.Var{}}
	out := []ast.Stmt{o.site.later}
	set := map[*types.Var]bool{}
	add := func(f *types.Var, e ast.Expr) {
		set[f] = true
		if holdsTable(f.Type()) {
			known := zeroFunctions(f.Type())
			if e != nil {
				if known = u.knows(e); known == nil {
					u.fail(e.Pos(), "Vergo cannot tell which functions this field has")
				}
			}
			if known == nil {
				return // Vergo refuses every use of the field.
			}
			kept, more := u.keep(known, pos)
			o.functions[f.Name()] = kept
			out = append(append(out, u.take()...), more...)
			return
		}
		if f.Name() == "_" || isLockType(f.Type()) {
			return
		}
		v := u.own(types.NewVar(pos, u.pkg.pkg, f.Name(), f.Type()))
		o.values[f.Name()] = v
		if e == nil {
			out = append(out, u.c.declaration(v, pos))
			return
		}
		x := u.expr(e)
		out = append(append(out, u.take()...), u.c.assignment(v, x, token.DEFINE, pos))
	}
	for i, e := range elements {
		f := s.Field(min(i, s.NumFields()-1))
		if pair, ok := e.(*ast.KeyValueExpr); ok {
			name := pair.Key.(*ast.Ident).Name
			f = s.Field(slices.IndexFunc(slices.Collect(s.Fields()), func(f *types.Var) bool { return f.Name() == name }))
			e = pair.Value
		}
		u.roots = []ast.Expr{e}
		add(f, e)
	}
	for f := range s.Fields() {
		if !set[f] {
			add(f, nil)
		}
	}
	return o, out
}

// zeroFunctions is the zero value of a field with functions, or nil if the copy
// does not follow its type.
func zeroFunctions(t types.Type) *functionVar {
	switch {
	case isFunctionMap(t):
		return &functionVar{list: true, mapped: true, null: true, room: &spareRoom{}}
	case isFunctionList(t), isStructList(t):
		return &functionVar{list: true, null: true}
	case isFunctionType(t):
		return &functionVar{elements: []*functionValue{{}}}
	}
	return nil
}

// objectField copies a selection of a field without functions.
func (u *copyUnit) objectField(x *ast.SelectorExpr) ast.Expr {
	o := u.objectAt(x.X)
	if o == nil {
		return nil
	}
	v := o.values[x.Sel.Name]
	if v == nil {
		u.fail(x.Pos(), "a field of a struct with functions is used in a way that Vergo does not follow")
	}
	n := u.c.use(v, x.Pos())
	u.retype(x, n)
	return n
}

// setFunctions copies an assignment to a list or a field with functions.
func (u *copyUnit) setFunctions(s *ast.AssignStmt) ([]ast.Stmt, bool) {
	if len(s.Lhs) != 1 || len(s.Rhs) != 1 || s.Tok != token.ASSIGN {
		return nil, false
	}
	known := u.holds(s.Lhs[0])
	if known == nil {
		return nil, false
	}
	place := u.placeOf(s.Lhs[0])
	if call := u.selfAppend(s.Lhs[0], s.Rhs[0]); call != nil && place != nil {
		more := u.appended(call)
		next, out := u.extend(known, more, place.site, call)
		place.set(next)
		return append(u.take(), out...), true
	}
	if _, field := ast.Unparen(s.Lhs[0]).(*ast.SelectorExpr); !field {
		return nil, false // plainStmt handles any other assignment to a variable.
	}
	if place == nil {
		u.fail(s.Pos(), "a change of a struct with functions that Vergo does not follow")
	}
	next := u.knows(s.Rhs[0])
	if next == nil {
		u.fail(s.Pos(), "Vergo cannot tell which function this is")
	}
	if t := u.src.info.TypeOf(s.Lhs[0]); u.conditional(place.site) && isFunctionType(t) {
		either, out := u.either(known.elements[0], next.elements[0], t, place.site, s)
		place.set(either)
		return append(u.take(), out...), true
	} else if u.conditional(place.site) {
		u.fail(s.Pos(), "a field with functions that depends on a branch or a loop")
	}
	kept, out := u.keep(next, s.Pos())
	place.set(kept)
	return append(u.take(), out...), true
}

// objectMethod returns the method m of the struct o for a call.
func (u *copyUnit) objectMethod(o *functionObject, x *ast.SelectorExpr, m *types.Func) *functionValue {
	recv := m.Signature().Recv().Type()
	src, decl := u.c.table.declaration(m)
	if decl == nil {
		return nil
	}
	if name := parameterNames(&functionCode{decl: decl}).recv; name != nil {
		from := src.info.Defs[name]
		if from == nil {
			return nil
		}
		if u.c.readsOnly(m) {
			record := u.snapshot(o, src.info, decl.Body, from, x.Pos())
			if v := u.recordMethod(record, m, recv, x.Pos()); v != nil {
				v.reads, v.version = o, o.version
				return v
			}
		}
	}
	return &functionValue{code: u.c.declared(m, nil, recv, x.Pos()), object: o}
}

// readsOnly reports whether the method m cannot change its receiver.
func (c *copier) readsOnly(m *types.Func) bool {
	if known, ok := c.readers[m]; ok {
		return known
	}
	c.readers[m] = false // for a method that calls itself
	src, decl := c.table.declaration(m)
	if decl == nil {
		return false
	}
	name := parameterNames(&functionCode{decl: decl}).recv
	if name == nil {
		c.readers[m] = true
	} else if from := src.info.Defs[name]; from != nil {
		c.readers[m] = !c.changesThrough(src.info, decl.Body, from)
	}
	return c.readers[m]
}

// changesThrough reports whether body assigns to a part of o, or takes the
// address of one.
func (c *copier) changesThrough(info *types.Info, body ast.Node, o types.Object) bool {
	found := false
	root := func(e ast.Expr) {
		for e != nil {
			switch x := e.(type) {
			case *ast.Ident:
				found = found || info.Uses[x] == o
				return
			case *ast.ParenExpr:
				e = x.X
			case *ast.SelectorExpr:
				e = x.X
			case *ast.IndexExpr:
				e = x.X
			case *ast.SliceExpr:
				e = x.X
			case *ast.StarExpr:
				e = x.X
			default:
				return
			}
		}
	}
	ast.Inspect(body, func(n ast.Node) bool {
		switch x := n.(type) {
		case *ast.AssignStmt:
			for _, e := range x.Lhs {
				root(e)
			}
		case *ast.IncDecStmt:
			root(x.X)
		case *ast.RangeStmt:
			root(x.Key)
			root(x.Value)
		case *ast.UnaryExpr:
			if x.Op == token.AND {
				root(x.X)
			}
		case *ast.CallExpr:
			switch builtinName(info, x) {
			case "append", "copy", "clear", "delete":
				root(x.Args[0])
			}
		case *ast.SelectorExpr:
			if sel := info.Selections[x]; sel != nil && sel.Kind() == types.MethodVal {
				m := sel.Obj().(*types.Func)
				if _, isLock, _ := lockMethod(m); !isLock && isPointerType(m.Signature().Recv().Type()) && !c.readsOnly(m) {
					root(x.X)
				}
			}
		}
		return !found
	})
	return found
}

// snapshot is the struct as it is now, with the fields that body reads.
func (u *copyUnit) snapshot(o *functionObject, info *types.Info, body ast.Node, from types.Object, pos token.Pos) *functionValue {
	read := map[string]bool{}
	u.c.fieldsRead(info, body, from, read, map[*types.Func]bool{})
	v := &functionValue{}
	var fields []recordField
	var free []freeVar
	for f := range o.typ.Underlying().(*types.Struct).Fields() {
		field := recordField{field: f, from: len(v.captures)}
		if known := o.functions[f.Name()]; known != nil && read[f.Name()] {
			inside := *known
			inside.lend()
			field.known = &inside
			v.captures = append(v.captures, inside.captures()...)
			free = append(free, freeVar{from: f, known: field.known})
		} else if value := o.values[f.Name()]; value != nil && read[f.Name()] {
			v.captures = append(v.captures, capture{typ: value.Type(), expr: func() ast.Expr { return u.c.use(value, pos) }})
		} else {
			continue
		}
		field.n = len(v.captures) - field.from
		fields = append(fields, field)
	}
	code := &functionCode{id: len(u.c.codes) + len(u.c.literals) + 1, name: "struct", record: fields, free: free}
	u.c.codes[fmt.Sprintf("snapshot|%d", code.id)] = code
	v.code = code
	return v
}

// fieldsRead adds the fields of o that body and the methods that it calls read.
func (c *copier) fieldsRead(info *types.Info, body ast.Node, o types.Object, read map[string]bool, seen map[*types.Func]bool) {
	ast.Inspect(body, func(n ast.Node) bool {
		x, ok := n.(*ast.SelectorExpr)
		if !ok {
			return true
		}
		if id, ok := ast.Unparen(x.X).(*ast.Ident); !ok || info.Uses[id] != o {
			return true
		}
		read[x.Sel.Name] = true
		m, ok := info.Uses[x.Sel].(*types.Func)
		if !ok || seen[m] {
			return true
		}
		seen[m] = true
		if src, decl := c.table.declaration(m); decl != nil {
			if name := parameterNames(&functionCode{decl: decl}).recv; name != nil && src.info.Defs[name] != nil {
				c.fieldsRead(src.info, decl.Body, src.info.Defs[name], read, seen)
			}
		}
		return true
	})
}

// lockedPart reports whether e is a lock in a struct that the copy keeps in
// parts. Such a struct is never nil.
func (u *copyUnit) lockedPart(e ast.Expr) bool {
	x, ok := ast.Unparen(e).(*ast.SelectorExpr)
	if !ok {
		id, ok := ast.Unparen(e).(*ast.Ident)
		return ok && (u.objects[u.src.info.Uses[id]] != nil || u.known[u.src.info.Uses[id]] != nil) // an embedded lock
	}
	return u.objectAt(x.X) != nil || u.recordAt(x.X) != nil
}
