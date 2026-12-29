package core

import (
	"go/ast"
	"go/token"
	"go/types"
	"slices"
)

// Vergo has no model of channels, but most code asks a context only whether it
// is done:
//
//	select {
//	case <-ctx.Done():
//		return ctx.Err()
//	case <-time.After(d):
//	}
//
// Package context documents that Err returns an error exactly if the channel is
// closed, and then always the same one. So a copy asks for the error instead:
//
//	err := ctx.Err()
//	switch {
//	case err != nil:
//		return err
//	default:
//	}
//
// The other case has no condition, because Go can choose it whenever its own
// channel is ready. A select that waits for anything else stays as it is, and so
// has no model.
//
// WithTimeout and the like return a context from outside, see standChild. Its
// cancel function changes nothing that the checked code can see, apart from what
// the context answers later, which can be anything. The copy leaves it out.

// contextState is the part of a copyUnit for contexts and timers.
type contextState struct {
	canceled map[types.Object]bool       // variables with a cancel function
	timers   map[types.Object]bool       // variables with a timer
	failed   map[types.Object]*types.Var // the errors of contexts that are done here
}

func isContext(t types.Type) bool {
	named, ok := types.Unalias(t).(*types.Named)
	return ok && named.Obj().Pkg() != nil && named.Obj().Pkg().Path() == "context" && named.Obj().Name() == "Context"
}

// contextCall returns the context x if e is a call of its method name.
func contextCall(info *types.Info, e ast.Expr, name string) ast.Expr {
	c, ok := ast.Unparen(e).(*ast.CallExpr)
	if !ok {
		return nil
	}
	s, ok := ast.Unparen(c.Fun).(*ast.SelectorExpr)
	if !ok || s.Sel.Name != name || !isContext(info.TypeOf(s.X)) {
		return nil
	}
	return s.X
}

// contextMaker returns the name of the function of package context that e calls,
// if it makes a context.
func contextMaker(info *types.Info, e ast.Expr) (*ast.CallExpr, string) {
	return packageCall(info, e, "context", "WithCancel", "WithDeadline", "WithTimeout", "WithValue")
}

func packageCall(info *types.Info, e ast.Expr, path string, names ...string) (*ast.CallExpr, string) {
	c, ok := ast.Unparen(e).(*ast.CallExpr)
	if !ok {
		return nil, ""
	}
	f := staticFunction(info, callee(c))
	if f == nil || f.Pkg() == nil || f.Pkg().Path() != path || f.Signature().Recv() != nil || !slices.Contains(names, f.Name()) {
		return nil, ""
	}
	return c, f.Name()
}

// contextValue returns the call of Value if e is ctx.Value(k).(T).
func contextValue(info *types.Info, e ast.Expr) (*ast.TypeAssertExpr, *ast.CallExpr) {
	a, ok := ast.Unparen(e).(*ast.TypeAssertExpr)
	if !ok || a.Type == nil || contextCall(info, a.X, "Value") == nil {
		return nil, nil
	}
	return a, ast.Unparen(a.X).(*ast.CallExpr)
}

// asksContext reports whether n is code that contextStmt or contextExpr copies.
func asksContext(info *types.Info, n ast.Node) bool {
	switch x := n.(type) {
	case *ast.SelectStmt:
		return true
	case *ast.TypeAssertExpr:
		_, c := contextValue(info, x)
		return c != nil || otherInterface(info, x) != nil
	case *ast.CallExpr:
		if c, _ := contextMaker(info, x); c != nil {
			return true
		}
		c, _ := packageCall(info, x, "time", "NewTimer")
		return c != nil
	}
	return false
}

func (u *copyUnit) trusts(pos token.Pos) ast.Stmt {
	return &ast.ExprStmt{X: u.stand(standMark, "context", nil, false, nil, nil, pos)}
}

// contextStmt copies a statement about contexts or timers.
func (u *copyUnit) contextStmt(s ast.Stmt) ([]ast.Stmt, bool) {
	info := u.src.info
	object := func(e ast.Expr) types.Object {
		if id, ok := ast.Unparen(e).(*ast.Ident); ok {
			return info.ObjectOf(id)
		}
		return nil
	}
	dropped := func(c *ast.CallExpr) bool {
		if o := object(c.Fun); o != nil && u.canceled[o] {
			return true
		}
		f, ok := ast.Unparen(c.Fun).(*ast.SelectorExpr)
		return ok && f.Sel.Name == "Stop" && object(f.X) != nil && u.timers[object(f.X)]
	}
	nothing := []ast.Stmt{&ast.EmptyStmt{Semicolon: s.Pos(), Implicit: true}}
	switch x := s.(type) {
	case *ast.SelectStmt:
		return u.selected(x)
	case *ast.DeferStmt:
		if dropped(x.Call) {
			return nothing, true
		}
	case *ast.ExprStmt:
		if c, ok := ast.Unparen(x.X).(*ast.CallExpr); ok && dropped(c) {
			return nothing, true
		}
	case *ast.AssignStmt:
		if len(x.Rhs) != 1 {
			break
		}
		if c, _ := packageCall(info, x.Rhs[0], "time", "NewTimer"); c != nil && len(x.Lhs) == 1 && x.Tok == token.DEFINE {
			o := object(x.Lhs[0])
			if o == nil || !u.onlyWaits(o) {
				break
			}
			if u.timers == nil {
				u.timers = map[types.Object]bool{}
			}
			u.timers[o] = true
			return []ast.Stmt{u.trusts(x.Pos()), u.evaluate(c.Args[0])}, true
		}
		if len(x.Lhs) != 2 {
			break
		}
		if c, name := contextMaker(info, x.Rhs[0]); c != nil && name != "WithValue" {
			cancel := ast.Unparen(x.Lhs[1]).(*ast.Ident)
			o := info.ObjectOf(cancel)
			if o != nil && (u.uses.assigned[o] != 1 || !u.around(o.(*types.Var))) {
				u.fail(cancel.Pos(), "a cancel function in a variable that is assigned again")
			}
			if u.canceled == nil {
				u.canceled = map[types.Object]bool{}
			}
			if o != nil {
				u.canceled[o] = true
			}
			child := u.child(c, name, c.Args[:1])
			var out []ast.Stmt
			for _, a := range c.Args[1:] {
				out = append(out, u.evaluate(a))
			}
			id, ok := ast.Unparen(x.Lhs[0]).(*ast.Ident)
			if !ok {
				u.fail(x.Pos(), "a new context that goes to something other than a variable")
			}
			if u.states[info.ObjectOf(id)].state != nil {
				return append(out, u.store(info.ObjectOf(id), child, x.Pos())), true
			}
			set := &ast.AssignStmt{Lhs: []ast.Expr{u.expr(id)}, TokPos: x.TokPos, Tok: token.ASSIGN, Rhs: []ast.Expr{child}}
			if info.Defs[id] != nil && id.Name != "_" {
				set.Tok = token.DEFINE
			}
			return append(out, set), true
		}
		if a, c := contextValue(info, x.Rhs[0]); c != nil {
			return u.valueOf(x, a, c), true
		}
		if a := otherInterface(info, x.Rhs[0]); a != nil && u.c.unknown && len(x.Lhs) == 2 {
			return u.hasInterface(x, a), true
		}
	}
	return nil, false
}

// contextExpr copies an expression about contexts, or returns nil.
func (u *copyUnit) contextExpr(x *ast.CallExpr) ast.Expr {
	info := u.src.info
	if !u.c.unknown {
		return nil
	}
	if ctx := contextCall(info, x, "Err"); ctx != nil {
		if id, ok := ast.Unparen(ctx).(*ast.Ident); ok {
			if err := u.failed[info.Uses[id]]; err != nil {
				return u.c.use(err, x.Pos())
			}
		}
		return nil
	}
	c, name := contextMaker(info, x)
	if c == nil {
		return nil
	}
	if name != "WithValue" {
		u.fail(x.Pos(), "a cancel function that does not go to a variable")
	}
	key := info.TypeOf(c.Args[1])
	if info.Types[c.Args[1]].IsNil() || types.IsInterface(key) || !types.Comparable(key) {
		u.fail(c.Args[1].Pos(), "a key for a context that may be nil or not comparable")
	}
	if !u.pure(c.Args[1], false) {
		u.fail(c.Args[1].Pos(), "a key for a context that is not a constant or a variable")
	}
	return u.child(c, name, []ast.Expr{c.Args[0], c.Args[2]})
}

// child is a call of a stand for a function that makes a context. The code
// outside gets the arguments.
func (u *copyUnit) child(c *ast.CallExpr, name string, from []ast.Expr) ast.Expr {
	parent := u.c.contextType(u.src.info.TypeOf(c))
	params, args := []types.Type{parent}, []ast.Expr{u.expr(from[0])}
	for _, a := range from[1:] {
		t := u.typ(types.Default(u.src.info.TypeOf(a)), a.Pos())
		if u.src.info.Types[a].IsNil() {
			continue
		}
		params, args = append(params, t), append(args, u.expr(a))
	}
	return u.stand(standChild, "context."+name, params, false, []types.Type{parent}, args, c.Pos())
}

// contextType returns context.Context from the results of a function that makes
// one.
func (c *copier) contextType(t types.Type) types.Type {
	if tuple, ok := t.(*types.Tuple); ok {
		return tuple.At(0).Type()
	}
	return t
}

// evaluate runs e for its panics only.
func (u *copyUnit) evaluate(e ast.Expr) ast.Stmt {
	return &ast.AssignStmt{Lhs: []ast.Expr{&ast.Ident{NamePos: e.Pos(), Name: "_"}}, TokPos: e.Pos(), Tok: token.ASSIGN, Rhs: []ast.Expr{u.expr(e)}}
}

// valueOf copies v, ok := ctx.Value(k).(T).
func (u *copyUnit) valueOf(x *ast.AssignStmt, a *ast.TypeAssertExpr, c *ast.CallExpr) []ast.Stmt {
	info, pos := u.src.info, x.Pos()
	if len(c.Args) != 1 || !u.pure(c.Args[0], false) {
		u.fail(c.Pos(), "a key for a context that is not a constant or a variable")
	}
	t := u.typ(info.TypeOf(a.Type), a.Pos())
	ctx := ast.Unparen(c.Fun).(*ast.SelectorExpr).X
	results := []types.Type{t, types.Typ[types.Bool]}
	set, vars := u.defineResults(u.stand(standValue, "Context.Value", []types.Type{info.TypeOf(ctx)}, false, results, []ast.Expr{u.expr(ctx)}, pos), results, "value")
	// Without such a value, Go gives the zero value.
	zero := &ast.IfStmt{If: pos, Cond: u.c.use(vars[1], pos), Body: &ast.BlockStmt{Lbrace: pos, Rbrace: x.End()},
		Else: &ast.BlockStmt{Lbrace: pos, Rbrace: x.End(), List: []ast.Stmt{
			&ast.AssignStmt{Lhs: []ast.Expr{u.c.use(vars[0], pos)}, TokPos: pos, Tok: token.ASSIGN, Rhs: []ast.Expr{u.c.zero(t, pos).expr()}},
		}}}
	return append([]ast.Stmt{set, zero}, u.assignEach(x, vars)...)
}

// otherInterface returns e if it asks whether something from outside also has the
// methods of another interface, as in s.(interface{ Close() error }).
func otherInterface(info *types.Info, e ast.Expr) *ast.TypeAssertExpr {
	a, ok := ast.Unparen(e).(*ast.TypeAssertExpr)
	if !ok || a.Type == nil {
		return nil
	}
	for _, t := range []types.Type{info.TypeOf(a.X), info.TypeOf(a.Type)} {
		if t == nil || !types.IsInterface(t) || !isDependency(t) {
			return nil
		}
		for m := range t.Underlying().(*types.Interface).Methods() {
			if !m.Exported() {
				return nil // The checked code has all types that have it.
			}
		}
	}
	return a
}

// hasInterface copies v, ok := s.(I) as v := other(s); ok := v != nil.
func (u *copyUnit) hasInterface(x *ast.AssignStmt, a *ast.TypeAssertExpr) []ast.Stmt {
	info, pos := u.src.info, x.Pos()
	from, to := u.typ(info.TypeOf(a.X), a.Pos()), u.typ(info.TypeOf(a.Type), a.Pos())
	name := "value"
	if n, ok := types.Unalias(from).(*types.Named); ok {
		name = n.Obj().Name()
	}
	set, vars := u.defineResults(u.stand(standType, name, []types.Type{from}, false, []types.Type{to}, []ast.Expr{u.expr(a.X)}, pos), []types.Type{to}, "other")
	has := u.c.binary(u.c.use(vars[0], pos), token.NEQ, u.c.null(to, pos), types.Typ[types.Bool], pos)
	ok := types.NewVar(pos, u.pkg.pkg, "ok", types.Typ[types.Bool])
	u.owned[ok] = true
	test := &ast.AssignStmt{Lhs: []ast.Expr{u.c.definition(ok)}, TokPos: pos, Tok: token.DEFINE, Rhs: []ast.Expr{has}}
	return append([]ast.Stmt{set, test}, u.assignEach(x, append(vars, ok))...)
}

// onlyWaits reports whether the code uses the timer o only to wait for it in a
// select, and to stop it without looking at the result.
func (u *copyUnit) onlyWaits(o types.Object) bool {
	info := u.src.info
	uses, fine := 0, 0
	named := func(e ast.Expr) bool {
		id, ok := ast.Unparen(e).(*ast.Ident)
		return ok && info.Uses[id] == o
	}
	stops := func(e ast.Expr) {
		if c, ok := ast.Unparen(e).(*ast.CallExpr); ok {
			if f, ok := ast.Unparen(c.Fun).(*ast.SelectorExpr); ok && f.Sel.Name == "Stop" && named(f.X) {
				fine++
			}
		}
	}
	ast.Inspect(u.decl, func(n ast.Node) bool {
		switch x := n.(type) {
		case *ast.Ident:
			if info.Uses[x] == o {
				uses++
			}
		case *ast.DeferStmt:
			stops(x.Call)
		case *ast.ExprStmt:
			stops(x.X)
		case *ast.CommClause:
			if e := received(x.Comm); e != nil {
				if f, ok := ast.Unparen(e).(*ast.SelectorExpr); ok && f.Sel.Name == "C" && named(f.X) {
					fine++
				}
			}
		}
		return true
	})
	return uses == fine
}

// received returns the channel of case <-c, without a use of the value.
func received(s ast.Stmt) ast.Expr {
	x, ok := s.(*ast.ExprStmt)
	if !ok {
		return nil
	}
	r, ok := ast.Unparen(x.X).(*ast.UnaryExpr)
	if !ok || r.Op != token.ARROW {
		return nil
	}
	return r.X
}

// selected copies a select that waits for contexts and for one other thing that
// happens at some time.
func (u *copyUnit) selected(x *ast.SelectStmt) ([]ast.Stmt, bool) {
	info, pos := u.src.info, x.Pos()
	type clause struct {
		*ast.CommClause
		context types.Object
		err     *types.Var
	}
	var done []clause
	var other *ast.CommClause
	out := []ast.Stmt{u.trusts(pos)}
	for _, s := range x.Body.List {
		c := s.(*ast.CommClause)
		if c.Comm != nil {
			channel := received(c.Comm)
			if channel == nil {
				return nil, false
			}
			if ctx := contextCall(info, channel, "Done"); ctx != nil {
				err := types.Universe.Lookup("error").Type()
				sel := types.NewMethodSet(info.TypeOf(ctx)).Lookup(nil, "Err")
				method := &ast.SelectorExpr{X: u.expr(ctx), Sel: u.c.use(sel.Obj(), c.Pos())}
				u.c.info.Selections[method] = sel
				u.c.info.Types[method] = types.TypeAndValue{Type: sel.Obj().Type()}
				call := &ast.CallExpr{Fun: method, Lparen: c.Pos(), Rparen: c.Pos()}
				u.c.info.Types[call] = types.TypeAndValue{Type: err}
				set, vars := u.defineResults(call, []types.Type{err}, "err")
				out = append(out, set)
				one := clause{CommClause: c, err: vars[0]}
				if id, ok := ast.Unparen(ctx).(*ast.Ident); ok {
					if o, ok := info.Uses[id].(*types.Var); ok && u.around(o) && !u.uses.shared[o] && !assigns(info, c, o) {
						one.context = o
					}
				}
				done = append(done, one)
				continue
			}
			if after, _ := packageCall(info, channel, "time", "After"); after != nil {
				out = append(out, u.evaluate(after.Args[0]))
			} else if f, ok := ast.Unparen(channel).(*ast.SelectorExpr); !ok || f.Sel.Name != "C" || !u.isTimer(f.X) {
				return nil, false
			}
		}
		if other != nil {
			return nil, false // The code can take either.
		}
		other = c
	}
	if other == nil {
		return nil, false // It may wait forever.
	}
	n := &ast.SwitchStmt{Switch: pos, Body: &ast.BlockStmt{Lbrace: x.Body.Lbrace, Rbrace: x.Body.Rbrace}}
	u.inner(false, func() {
		for _, c := range done {
			cond := u.c.binary(u.c.use(c.err, c.Pos()), token.NEQ, u.c.null(c.err.Type(), c.Pos()), types.Typ[types.Bool], c.Pos())
			old := u.failed
			if c.context != nil {
				u.failed = map[types.Object]*types.Var{c.context: c.err}
				for o, err := range old {
					if o != c.context {
						u.failed[o] = err
					}
				}
			}
			n.Body.List = append(n.Body.List, &ast.CaseClause{Case: c.Case, List: []ast.Expr{cond}, Colon: c.Colon, Body: u.block(c.Body)})
			u.failed = old
		}
		n.Body.List = append(n.Body.List, &ast.CaseClause{Case: other.Case, Colon: other.Colon, Body: u.block(other.Body)})
	})
	return append(out, n), true
}

func (u *copyUnit) isTimer(e ast.Expr) bool {
	id, ok := ast.Unparen(e).(*ast.Ident)
	return ok && u.timers[u.src.info.Uses[id]]
}

// assigns reports whether code in n sets o.
func assigns(info *types.Info, n ast.Node, o types.Object) bool {
	found := false
	set := func(e ast.Expr) {
		if id, ok := ast.Unparen(e).(*ast.Ident); ok && info.ObjectOf(id) == o {
			found = true
		}
	}
	ast.Inspect(n, func(n ast.Node) bool {
		switch x := n.(type) {
		case *ast.AssignStmt:
			for _, e := range x.Lhs {
				set(e)
			}
		case *ast.RangeStmt:
			if x.Key != nil {
				set(x.Key)
			}
			if x.Value != nil {
				set(x.Value)
			}
		}
		return !found
	})
	return found
}
