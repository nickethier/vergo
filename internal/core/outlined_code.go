package core

import (
	"go/ast"
	"go/token"
	"go/types"
	"slices"
)

// A model repeats the rest of a function after each way through a branch. A loop
// over ten functions that can each end it, or a list that five branches add to,
// would make it far too large. A copy with such code has the branches in
// functions of their own, where the ways come together again:
//
//	for _, c := range checks {          left, err := part_1(s)
//		if err := c(s); err != nil {    if left {
//			return err                      return err
//		}                               }
//	}                                   left, err = part_2(s) …
//
// Such a function gets the variables that the code reads. It returns the ones
// that the code assigns, which way it left, and what it returns.

// maxPlainPasses is how many functions a loop can have before that is worth it.
const maxPlainPasses = 3

// outlineSites counts what makes a copy large.
type outlineSites struct {
	on     bool // Such code goes to functions of its own.
	guards int  // assignments of functions that depend on a branch
	long   bool // a loop with a branch over more than maxPlainPasses functions
}

func (o outlineSites) wanted() bool { return o.guards > 1 || o.long }

// outlineCode is what an outlined piece of code does.
type outlineCode struct {
	u        *copyUnit
	free     []*types.Var // variables from around it
	assigned []*types.Var
	exits    []*types.Label // where it can go, other than to its end. A return is nil.
	results  []types.Type   // of the function around it
	leaves   map[ast.Stmt]int
	uses     map[*types.Var][]*ast.Ident
	ok       bool
}

// outlinePass is outlineStmts for one pass of a loop. The model has the text of
// each earlier pass in place of a variable that it assigned. So two variables
// would double the model with each pass.
func (u *copyUnit) outlinePass(s ast.Stmt, at ast.Node) []ast.Stmt {
	return u.outlineStmts([]ast.Stmt{s}, at, 1)
}

// outlineStmts puts statements of the copy into a function of their own. It
// returns them as they are if they do more than such a function can, or assign
// to more variables from around them than most.
func (u *copyUnit) outlineStmts(list []ast.Stmt, at ast.Node, most int) []ast.Stmt {
	o := &outlineCode{u: u, leaves: map[ast.Stmt]int{}, uses: map[*types.Var][]*ast.Ident{}, ok: len(u.gives) == 0 && !u.returns && !u.unfollowed}
	o.read(list)
	if !o.ok || len(o.assigned) > most {
		return list
	}
	return o.call(list, at.Pos(), at.End())
}

func (o *outlineCode) read(list []ast.Stmt) {
	info := o.u.c.info
	defined := map[types.Object]bool{}
	each := func(f func(ast.Node)) {
		for _, s := range list {
			ast.Inspect(s, func(n ast.Node) bool {
				if n != nil {
					f(n)
				}
				return o.ok
			})
		}
	}
	each(func(n ast.Node) {
		if id, ok := n.(*ast.Ident); ok && info.Defs[id] != nil {
			defined[info.Defs[id]] = true
		}
		if v := info.Implicits[n]; v != nil {
			defined[v] = true
		}
	})
	outer := func(e ast.Expr) *types.Var {
		id, ok := ast.Unparen(e).(*ast.Ident)
		if !ok {
			return nil
		}
		v, ok := info.Uses[id].(*types.Var)
		if !ok || defined[v] || v.IsField() || v.Pkg() != nil && v.Parent() == v.Pkg().Scope() && v.Parent() != nil {
			return nil
		}
		return v
	}
	assigns := func(e ast.Expr) {
		if e == nil {
			return
		}
		id, ok := ast.Unparen(e).(*ast.Ident)
		if !ok {
			o.ok = false // Something outside could share what it changes.
			return
		}
		if v := outer(id); v != nil && !slices.Contains(o.assigned, v) {
			o.assigned = append(o.assigned, v)
		}
	}
	each(func(n ast.Node) {
		switch x := n.(type) {
		case *ast.FuncLit, *ast.DeferStmt, *ast.GoStmt, *ast.SelectStmt, *ast.SendStmt, *ast.CommClause:
			o.ok = false
		case *ast.UnaryExpr:
			_, literal := ast.Unparen(x.X).(*ast.CompositeLit)
			o.ok = o.ok && (x.Op != token.AND || literal) && x.Op != token.ARROW
		case *ast.SliceExpr:
			o.ok = o.ok && !isType[*types.Array](info.TypeOf(x.X))
		case *ast.SelectorExpr:
			if sel := info.Selections[x]; sel != nil && sel.Kind() == types.MethodVal {
				o.ok = o.ok && isPointerType(info.TypeOf(x.X)) == isPointerType(sel.Obj().(*types.Func).Signature().Recv().Type())
			}
		case *ast.CallExpr:
			o.ok = o.ok && builtinName(info, x) != "recover"
		case *ast.AssignStmt:
			for _, e := range x.Lhs {
				assigns(e)
			}
		case *ast.LabeledStmt:
			switch x.Stmt.(type) {
			case *ast.ReturnStmt, *ast.BranchStmt:
				o.ok = false
			}
		case *ast.IncDecStmt:
			assigns(x.X)
		case *ast.RangeStmt:
			if x.Tok == token.ASSIGN {
				assigns(x.Key)
				assigns(x.Value)
			}
		case *ast.Ident:
			v := outer(x)
			if v == nil {
				return
			}
			if o.uses[v] = append(o.uses[v], x); len(o.uses[v]) == 1 {
				o.free = append(o.free, v)
				o.ok = o.ok && passesByValue(v.Type())
			}
		case *ast.ReturnStmt:
			if o.u.inside != nil {
				o.ok = false
				return
			}
			o.results = o.u.resultTypes()
			o.ok = o.ok && len(x.Results) == len(o.results)
			o.leave(x, nil)
		}
	})
	o.jumps(list, defined)
}

func (o *outlineCode) leave(s ast.Stmt, to *types.Label) {
	i := slices.Index(o.exits, to)
	if i < 0 {
		i = len(o.exits)
		o.exits = append(o.exits, to)
	}
	o.leaves[s] = i + 1
}

// jumps finds the statements that go to code outside of the list.
func (o *outlineCode) jumps(list []ast.Stmt, defined map[types.Object]bool) {
	var visit func(root ast.Node, loop, other bool)
	visit = func(root ast.Node, loop, other bool) {
		ast.Inspect(root, func(n ast.Node) bool {
			switch x := n.(type) {
			case *ast.ForStmt, *ast.RangeStmt:
				if n != root {
					visit(n, true, true)
					return false
				}
			case *ast.SwitchStmt, *ast.TypeSwitchStmt:
				if n != root {
					visit(n, loop, true)
					return false
				}
			case *ast.BranchStmt:
				if x.Label == nil {
					o.ok = o.ok && (x.Tok == token.CONTINUE && loop || x.Tok != token.CONTINUE && other)
					break
				}
				to, _ := o.u.c.info.Uses[x.Label].(*types.Label)
				if defined[to] {
					break
				}
				if o.ok = o.ok && x.Tok == token.BREAK && to != nil; o.ok {
					o.leave(x, to)
				}
			}
			return o.ok
		})
	}
	for _, s := range list {
		// The statement itself can take a break too.
		visit(&ast.BlockStmt{List: []ast.Stmt{s}}, false, false)
	}
}

// passesByValue is false for a type that leads to memory which something else
// may change.
func passesByValue(t types.Type) bool {
	switch x := t.Underlying().(type) {
	case *types.Basic:
		return true
	case *types.Slice:
		return passesByValue(x.Elem())
	case *types.Array:
		return passesByValue(x.Elem())
	case *types.Interface:
		return isError(t)
	case *types.Struct:
		for f := range x.Fields() {
			if !passesByValue(f.Type()) {
				return false
			}
		}
		return true
	}
	return false
}

func isType[T types.Type](t types.Type) bool {
	_, ok := t.Underlying().(T)
	return ok
}

// resultTypes are those of the function that this unit is a copy of.
func (u *copyUnit) resultTypes() []types.Type {
	var sig *types.Signature
	if lit, ok := u.node.(*ast.FuncLit); ok {
		sig = u.src.info.TypeOf(lit).(*types.Signature)
	} else {
		sig = u.src.info.Defs[u.decl.Name].(*types.Func).Signature()
	}
	var out []types.Type
	for _, t := range tupleTypes(sig.Results()) {
		out = append(out, u.typ(t, u.node.Pos()))
	}
	return out
}

// call declares the function and returns statements that call it.
func (o *outlineCode) call(list []ast.Stmt, pos, end token.Pos) []ast.Stmt {
	u, c := o.u, o.u.c
	params, results := &ast.FieldList{Opening: pos, Closing: pos}, &ast.FieldList{}
	unnamed := func() *ast.Field { return &ast.Field{Type: &ast.Ident{NamePos: pos, Name: "_"}} }
	var in, out []*types.Var
	var args []ast.Expr
	inside := map[*types.Var]*types.Var{}
	for _, v := range o.free {
		p := types.NewParam(pos, u.pkg.pkg, v.Name(), v.Type())
		inside[v], in = p, append(in, p)
		params.List = append(params.List, &ast.Field{Names: []*ast.Ident{c.definition(p)}, Type: &ast.Ident{NamePos: pos, Name: "_"}})
		args = append(args, c.use(v, pos))
		for _, id := range o.uses[v] {
			c.info.Uses[id] = p
		}
	}
	add := func(t types.Type) {
		out = append(out, types.NewVar(pos, u.pkg.pkg, "", t))
		results.List = append(results.List, unnamed())
	}
	var left []ast.Expr
	fresh := false
	variable := func(name string, t types.Type) *types.Var {
		v := u.own(types.NewVar(pos, u.pkg.pkg, name, t))
		left, fresh = append(left, c.definition(v)), true
		add(t)
		return v
	}
	// With one way out, a yes says that the code took it. Otherwise there is a number.
	var at *types.Var
	switch len(o.exits) {
	case 0:
	case 1:
		at = variable("left", types.Typ[types.Bool])
	default:
		at = variable("at", types.Typ[types.Int])
	}
	for _, v := range o.assigned {
		left = append(left, c.use(v, pos))
		add(v.Type())
	}
	var returned []*types.Var
	if slices.Contains(o.exits, nil) {
		for _, t := range o.results {
			returned = append(returned, variable("returned", t))
		}
	}
	// leave is a return statement of the new function.
	leave := func(exit int, values []ast.Expr, pos token.Pos) ast.Stmt {
		r := &ast.ReturnStmt{Return: pos}
		if len(o.exits) == 1 {
			r.Results = append(r.Results, c.truth(exit != 0, pos))
		} else if at != nil {
			r.Results = append(r.Results, c.number(int64(exit), pos))
		}
		for _, v := range o.assigned {
			r.Results = append(r.Results, c.use(inside[v], pos))
		}
		for i, v := range returned {
			if values != nil {
				r.Results = append(r.Results, values[i])
			} else {
				zero := c.zero(v.Type(), pos)
				r.Results = append(r.Results, zero.expr())
			}
		}
		return r
	}
	body := o.leaving(list, leave)
	body = append(body, leave(0, nil, end))
	fn := types.NewFunc(pos, u.pkg.pkg, u.pkg.unique(u.name+"_part"), types.NewSignatureType(nil, nil, nil, types.NewTuple(in...), types.NewTuple(out...), false))
	decl := &ast.FuncDecl{Name: c.definition(fn), Type: &ast.FuncType{Func: pos, Params: params, Results: results}, Body: &ast.BlockStmt{Lbrace: pos, List: body, Rbrace: end}}
	for p := u; p != nil; p = p.inside {
		if p.mixed {
			decl.Doc = mixedSource
		}
	}
	c.add(u.pkg, u.src, u.decl, decl)
	call := &ast.CallExpr{Fun: c.use(fn, pos), Lparen: pos, Args: args, Rparen: pos}
	switch len(out) {
	case 0:
		c.info.Types[call] = types.TypeAndValue{Type: types.NewTuple()}
		return []ast.Stmt{&ast.ExprStmt{X: call}}
	case 1:
		c.info.Types[call] = types.TypeAndValue{Type: out[0].Type()}
	default:
		c.info.Types[call] = types.TypeAndValue{Type: types.NewTuple(out...)}
	}
	tok := token.ASSIGN
	if fresh {
		tok = token.DEFINE
	}
	done := []ast.Stmt{&ast.AssignStmt{Lhs: left, TokPos: pos, Tok: tok, Rhs: []ast.Expr{call}}}
	for i, to := range o.exits {
		var s ast.Stmt
		if to == nil {
			r := &ast.ReturnStmt{Return: pos}
			for _, v := range returned {
				r.Results = append(r.Results, c.use(v, pos))
			}
			s = r
		} else {
			s = &ast.BranchStmt{TokPos: pos, Tok: token.BREAK, Label: c.use(to, pos)}
		}
		here := ast.Expr(c.use(at, pos))
		if len(o.exits) > 1 {
			here = c.binary(c.use(at, pos), token.EQL, c.number(int64(i+1), pos), types.Typ[types.Bool], pos)
		}
		done = append(done, &ast.IfStmt{If: pos, Cond: here, Body: &ast.BlockStmt{Lbrace: pos, List: []ast.Stmt{s}, Rbrace: end}})
	}
	return done
}

// leaving replaces the statements that go to code outside of the list.
func (o *outlineCode) leaving(list []ast.Stmt, leave func(int, []ast.Expr, token.Pos) ast.Stmt) []ast.Stmt {
	var stmts func([]ast.Stmt)
	stmts = func(list []ast.Stmt) {
		for i, s := range list {
			if exit := o.leaves[s]; exit != 0 {
				var values []ast.Expr
				if r, ok := s.(*ast.ReturnStmt); ok {
					values = r.Results
				}
				list[i] = leave(exit, values, s.Pos())
				continue
			}
			ast.Inspect(s, func(n ast.Node) bool {
				switch x := n.(type) {
				case *ast.BlockStmt:
					stmts(x.List)
					return false
				case *ast.CaseClause:
					stmts(x.Body)
					return false
				}
				return true
			})
		}
	}
	list = slices.Clone(list)
	stmts(list)
	return list
}
