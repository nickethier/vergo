package core

import (
	"go/ast"
	"go/token"
	"go/types"
	"slices"
)

// A literal can change a number or a slice around it, as in
//
//	total := 0
//	each(xs, func(x int) { total += x })
//
// The copy keeps such variables in one local struct, and the literal gets its
// address. Vergo follows a struct that a function lends to others. A slice whose
// elements have pointer methods goes there too, see slice_elements.go.

// sharedState is the struct for the variables of one copy.
type sharedState struct {
	typ     *types.Named
	fields  map[types.Object]*types.Var
	local   *types.Var // the struct in the copy that declares the variables
	choices map[stateField]*types.Selection
}

type stateField struct {
	pointer bool
	field   *types.Var
}

// stateRef is how a copy reaches a variable: through its own struct, or a
// parameter with the address of the struct of another copy.
type stateRef struct {
	state *sharedState
	from  *types.Var
	// field is the variable in the source if it is not the one that the code
	// names, see listName.
	field types.Object
}

// share finds the variables of this copy that belong in a struct.
func (u *copyUnit) share() {
	u.states = map[types.Object]stateRef{}
	if u.direct {
		return
	}
	elements := u.elementSlices()
	if u.c.more.writes {
		_, body := u.source()
		for o := range writtenSlices(u.src.info, body) {
			if !elements[o].IsValid() {
				elements[o] = o.Pos()
			}
		}
		if u.c.more.lists {
			for _, o := range u.lentLists(body) {
				elements[o] = o.Pos()
			}
		}
	}
	if len(u.uses.changed)+len(elements) == 0 {
		return
	}
	info := u.src.info
	var shared []*types.Var
	add := func(id *ast.Ident) {
		if o, ok := info.Defs[id].(*types.Var); ok && u.names[o] == nil && (u.uses.changed[o] || elements[o].IsValid()) && !holdsFunctions(o.Type()) {
			if _, ok := u.typ(o.Type(), o.Pos()).Underlying().(*types.Struct); !ok {
				shared = append(shared, o)
			}
		}
	}
	// A variable in a loop is a new one in each pass. One field is enough for
	// all of them: the declaration sets it again, and no function that Vergo
	// follows outlives the pass that made it. See outlives for loops that are
	// written out.
	list := func(list []ast.Stmt) {
		for _, s := range list {
			switch x := s.(type) {
			case *ast.AssignStmt:
				for _, e := range x.Lhs {
					if id, ok := e.(*ast.Ident); ok && x.Tok == token.DEFINE {
						add(id)
					}
				}
			case *ast.DeclStmt:
				for _, spec := range x.Decl.(*ast.GenDecl).Specs {
					if v, ok := spec.(*ast.ValueSpec); ok {
						for _, id := range v.Names {
							add(id)
						}
					}
				}
			}
		}
	}
	params, body := u.source()
	for _, f := range params {
		for _, id := range f.Names {
			add(id)
		}
	}
	for _, id := range u.sharedResults() {
		add(id)
	}
	ast.Inspect(body, func(n ast.Node) bool {
		switch x := n.(type) {
		case *ast.FuncLit:
			return false
		case *ast.BlockStmt:
			list(x.List)
		case *ast.CaseClause:
			list(x.Body)
		}
		return true
	})
	if len(shared) == 0 {
		return
	}
	state := &sharedState{fields: map[types.Object]*types.Var{}, choices: map[stateField]*types.Selection{}}
	var fields []*types.Var
	names := map[string]int{}
	for _, o := range shared {
		name := o.Name()
		for names[name] != 0 {
			name += "_"
		}
		names[name]++
		f := types.NewField(o.Pos(), u.pkg.pkg, name, u.typ(o.Type(), o.Pos()), false)
		state.fields[o] = f
		fields = append(fields, f)
	}
	name := types.NewTypeName(u.node.Pos(), u.pkg.pkg, u.pkg.unique(u.name+"_state"), nil)
	u.pkg.pkg.Scope().Insert(name)
	state.typ = types.NewNamed(name, types.NewStruct(fields, nil), nil)
	state.local = types.NewVar(u.node.Pos(), u.pkg.pkg, "state", state.typ)
	u.owned[state.local] = true
	u.local = state.local
	u.reach(state, state.local)
}

// source returns the parameters and the body that the copy is made from.
func (u *copyUnit) source() ([]*ast.Field, *ast.BlockStmt) {
	if lit, ok := u.node.(*ast.FuncLit); ok {
		return lit.Type.Params.List, lit.Body
	}
	params := u.decl.Type.Params.List
	if u.decl.Recv != nil {
		params = slices.Concat(u.decl.Recv.List, params)
	}
	return params, u.decl.Body
}

// sharedResults are the named results that can be in the struct. Its fields start
// as zero, as the results do. A deferred call could change a result after the
// return, so there are none in a function with defer.
func (u *copyUnit) sharedResults() []*ast.Ident {
	if !u.c.more.lists || u.node != ast.Node(u.decl) || u.inside != nil || u.returns || len(u.gives) != 0 || u.decl.Type.Results == nil || defers(u.decl) {
		return nil
	}
	var out []*ast.Ident
	for _, f := range u.decl.Type.Results.List {
		out = append(out, f.Names...)
	}
	if slices.ContainsFunc(out, func(id *ast.Ident) bool { return id.Name == "_" }) {
		return nil
	}
	return out
}

// namesResults adds the results to a return without them, if one is in the
// struct.
func (u *copyUnit) namesResults(x *ast.ReturnStmt) ast.Stmt {
	names := u.sharedResults()
	if len(x.Results) != 0 || !slices.ContainsFunc(names, func(id *ast.Ident) bool { return u.states[u.src.info.Defs[id]].state != nil }) {
		return nil
	}
	out := &ast.ReturnStmt{Return: x.Return}
	for _, id := range names {
		if o := u.src.info.Defs[id]; u.states[o].state != nil {
			out.Results = append(out.Results, u.load(o, x.Pos()))
		} else {
			out.Results = append(out.Results, u.c.use(u.variable(o.(*types.Var)), x.Pos()))
		}
	}
	return out
}

// stateAddress is the address of the struct with a variable.
func (u *copyUnit) stateAddress(ref stateRef, pos token.Pos) capture {
	if isPointerType(ref.from.Type()) {
		return u.captured(ref.from)
	}
	return u.addressOf(ref.from, pos)
}

func (u *copyUnit) reach(state *sharedState, from *types.Var) {
	for o := range state.fields {
		u.states[o] = stateRef{state: state, from: from}
	}
}

// whole copies a function body. It starts with the struct for the variables
// that literals change.
func (u *copyUnit) whole(b *ast.BlockStmt) *ast.BlockStmt {
	later := u.parameterSite(b)
	out := u.body(b)
	params, _ := u.source()
	var first []ast.Stmt
	for _, f := range params {
		for _, id := range f.Names {
			if o := u.src.info.Defs[id]; o != nil && u.names[o] == nil && u.states[o].state != nil {
				first = append(first, u.store(o, u.c.use(u.vars[o], b.Lbrace), b.Lbrace))
			}
		}
	}
	for _, ref := range u.states {
		if ref.from == u.local {
			spec := &ast.ValueSpec{Names: []*ast.Ident{u.c.definition(ref.from)}, Type: &ast.Ident{NamePos: b.Lbrace, Name: "_"}}
			first = slices.Insert(first, 0, ast.Stmt(&ast.DeclStmt{Decl: &ast.GenDecl{TokPos: b.Lbrace, Tok: token.VAR, Specs: []ast.Spec{spec}}}))
			break
		}
	}
	out.List = slices.Concat(first, later(), u.follow(b.Lbrace), out.List)
	return out
}

// parameterSite lets the body b assign to a parameter with functions, see later.
// Once the body is copied, the result has the variables for that.
func (u *copyUnit) parameterSite(b *ast.BlockStmt) func() []ast.Stmt {
	site := u.declaredHere(b.Lbrace)
	for o := range u.known {
		if u.sites[o] == nil && within(u.node, o.Pos()) && o.Pos() < b.Lbrace {
			u.sites[o] = site
		}
	}
	return func() []ast.Stmt {
		if len(site.later.List) == 0 {
			return nil
		}
		return []ast.Stmt{site.later}
	}
}

// store sets the field for o.
func (u *copyUnit) store(o types.Object, to ast.Expr, pos token.Pos) ast.Stmt {
	return &ast.AssignStmt{Lhs: []ast.Expr{u.load(o, pos)}, TokPos: pos, Tok: token.ASSIGN, Rhs: []ast.Expr{to}}
}

// load is the field for o.
func (u *copyUnit) load(o types.Object, pos token.Pos) ast.Expr {
	if u.unfollowed {
		u.fail(pos, "a function literal that Vergo does not follow uses "+o.Name()+", which a function literal changes")
	}
	ref := u.states[o]
	if ref.field != nil {
		o = ref.field
	}
	field := ref.state.fields[o]
	e := &ast.SelectorExpr{X: u.c.use(ref.from, pos), Sel: u.c.use(field, pos)}
	tv := u.c.addressable()
	tv.Type = field.Type()
	u.c.info.Types[e] = tv
	u.c.info.Selections[e] = ref.state.choose(u.c.fset, field, isPointerType(ref.from.Type()))
	return e
}

// choose returns the selection of a field. Only the type checker can make one.
func (s *sharedState) choose(fset *token.FileSet, field *types.Var, pointer bool) *types.Selection {
	key := stateField{pointer, field}
	if known := s.choices[key]; known != nil {
		return known
	}
	pkg := types.NewPackage(field.Pkg().Path(), field.Pkg().Name())
	var t types.Type = s.typ
	if pointer {
		t = types.NewPointer(t)
	}
	pkg.Scope().Insert(types.NewVar(token.NoPos, pkg, "state", t))
	e := &ast.SelectorExpr{X: ast.NewIdent("state"), Sel: ast.NewIdent(field.Name())}
	info := &types.Info{Selections: map[*ast.SelectorExpr]*types.Selection{}}
	if err := types.CheckExpr(fset, pkg, token.NoPos, e, info); err != nil || info.Selections[e] == nil {
		panic(copyError{pos: field.Pos(), msg: "unsupported variable that a function literal changes: " + field.Name()})
	}
	s.choices[key] = info.Selections[e]
	return s.choices[key]
}

// declares copies a statement that declares variables in the struct, or sets one
// beside a new variable. It reports false if there are none.
func (u *copyUnit) declares(s ast.Stmt) ([]ast.Stmt, bool) {
	info := u.src.info
	shared := func(id *ast.Ident) types.Object {
		if o := info.ObjectOf(id); o != nil && u.states[o].state != nil {
			return o
		}
		return nil
	}
	var stores []ast.Stmt
	switch x := s.(type) {
	case *ast.AssignStmt:
		if x.Tok != token.DEFINE {
			return nil, false
		}
		if len(x.Lhs) == 1 && len(x.Rhs) == 1 {
			o := shared(x.Lhs[0].(*ast.Ident))
			if o == nil {
				return nil, false
			}
			return []ast.Stmt{u.store(o, u.expr(x.Rhs[0]), x.TokPos)}, true
		}
		// A field cannot stand on the left of :=, so a new variable takes the value.
		set := map[int]*types.Var{}
		for i, e := range x.Lhs {
			if o := shared(e.(*ast.Ident)); o != nil {
				v := types.NewVar(e.Pos(), u.pkg.pkg, o.Name(), u.typ(o.Type(), e.Pos()))
				set[i] = v
				stores = append(stores, u.store(o, u.c.use(v, e.Pos()), e.Pos()))
			}
		}
		if len(set) == 0 {
			return nil, false
		}
		out := u.generic(x).(*ast.AssignStmt)
		for i, v := range set {
			out.Lhs[i] = u.c.definition(v)
		}
		return append([]ast.Stmt{out}, stores...), true
	case *ast.DeclStmt:
		decl := x.Decl.(*ast.GenDecl)
		if !slices.ContainsFunc(decl.Specs, func(spec ast.Spec) bool {
			v, ok := spec.(*ast.ValueSpec)
			return ok && slices.ContainsFunc(v.Names, func(id *ast.Ident) bool { return shared(id) != nil })
		}) {
			return nil, false
		}
		// The value of a variable can use the ones above it.
		var out []ast.Stmt
		for _, spec := range decl.Specs {
			one := *decl
			one.Specs = []ast.Spec{spec}
			out = append(out, u.generic(&ast.DeclStmt{Decl: &one}).(ast.Stmt))
			if v, ok := spec.(*ast.ValueSpec); ok {
				for _, id := range v.Names {
					if o := shared(id); o != nil {
						out = append(out, u.store(o, u.c.use(u.vars[o], id.Pos()), id.Pos()))
					}
				}
			}
		}
		return out, true
	}
	return nil, false
}
