package core

import (
	"go/ast"
	"go/token"
	"go/types"
	"maps"
	"slices"
	"strings"

	"golang.org/x/tools/go/ssa"
)

// A helper often changes a list of its caller, and may return it as well:
//
//	func unique(in []int) []int {
//		slices.Sort(in)
//		return slices.Compact(in)
//	}
//
// The model of a function has only its results, so the caller would not see the
// change. For a function that has no other model, a copy has the code of the
// helper where the call is. If the argument is a variable, the code uses that
// variable in place of its parameter, so there is one name for the list, and a
// later read of the variable finds the new elements. Every other argument gets a
// variable of its own. checkOwnedSlices then rejects a read of the list through
// a second name, as after a call of unique(x[:2]).
//
// The code of the helper runs before the statement with the call, see inline.go.
//
// Nobody looks at the lists that a rule gets when the rule is done. So a rule can
// change them too, which its copy does in a copy of the list. This is right only
// if no other input leads to the same memory, see ownLists.

// changedLists finds the parameters of f, with the receiver, that are slices
// whose elements f may change. It misses those that f changes through another
// struct or a function value. Then the caller gets no copy that has the code of f.
func (t *sourceTable) changedLists(f *types.Func) map[types.Object]bool {
	f = f.Origin()
	if known, ok := t.lists[f]; ok {
		return known
	}
	if t.lists == nil {
		t.lists = map[*types.Func]map[types.Object]bool{}
	}
	t.lists[f] = nil // for a function that calls itself
	src, decl := t.declaration(f)
	if decl == nil {
		return nil
	}
	info := src.info
	params := map[types.Object]bool{}
	add := func(v *types.Var) {
		if v == nil {
			return
		}
		if _, ok := v.Type().Underlying().(*types.Slice); ok {
			params[v] = true
		}
	}
	add(f.Signature().Recv())
	for v := range f.Signature().Params().Variables() {
		add(v)
	}
	if len(params) == 0 {
		return nil
	}
	// The parameters whose memory a variable may have.
	from := map[types.Object]map[types.Object]bool{}
	for p := range params {
		from[p] = map[types.Object]bool{p: true}
	}
	out := map[types.Object]bool{}
	for more := true; more; {
		more = false
		mark := func(e ast.Expr) {
			for p := range from[listVariable(info, e)] {
				out[p] = true
			}
		}
		join := func(to types.Object, e ast.Expr) {
			for p := range from[listVariable(info, e)] {
				if to != nil && !from[to][p] {
					if from[to] == nil {
						from[to] = map[types.Object]bool{}
					}
					from[to][p], more = true, true
				}
			}
		}
		ast.Inspect(decl.Body, func(n ast.Node) bool {
			switch x := n.(type) {
			case *ast.AssignStmt:
				for i, e := range x.Lhs {
					if id, ok := ast.Unparen(e).(*ast.Ident); !ok {
						mark(elementsOf(info, e))
					} else if len(x.Lhs) == len(x.Rhs) {
						join(info.ObjectOf(id), x.Rhs[i])
					}
				}
			case *ast.ValueSpec:
				for i, id := range x.Names {
					if len(x.Names) == len(x.Values) {
						join(info.Defs[id], x.Values[i])
					}
				}
			case *ast.IncDecStmt:
				mark(elementsOf(info, x.X))
			case *ast.UnaryExpr:
				if x.Op == token.AND {
					mark(elementsOf(info, x.X))
				}
			case *ast.CallExpr:
				for _, e := range t.changedArguments(info, x) {
					mark(e)
				}
			}
			return true
		})
	}
	if len(out) != 0 {
		t.lists[f] = out
	}
	return t.lists[f]
}

// changedArguments lists the arguments of a call whose elements it may change.
func (t *sourceTable) changedArguments(info *types.Info, x *ast.CallExpr) []ast.Expr {
	switch builtinName(info, x) {
	case "copy", "clear":
		return x.Args[:1]
	}
	g := staticFunction(info, callee(x))
	if g == nil || g.Pkg() == nil {
		return nil
	}
	if sorterOf(g) != "" && len(x.Args) != 0 {
		return x.Args[:1]
	}
	if g.Pkg().Path() == "slices" && len(x.Args) != 0 {
		switch g.Name() {
		case "Insert", "Delete", "DeleteFunc", "Replace", "CompactFunc":
			return x.Args[:1]
		}
		return nil
	}
	changed := t.changedLists(g)
	if len(changed) == 0 {
		return nil
	}
	var out []ast.Expr
	sig := g.Origin().Signature()
	if sel, ok := callee(x).(*ast.SelectorExpr); ok && sig.Recv() != nil && changed[sig.Recv()] && info.Selections[sel] != nil {
		out = append(out, sel.X)
	}
	for i, e := range x.Args {
		// The last arguments of f(xs ...T) are in a new list, unless there is one.
		if i < sig.Params().Len() && changed[sig.Params().At(i)] && (!sig.Variadic() || i < sig.Params().Len()-1 || x.Ellipsis.IsValid()) {
			out = append(out, e)
		}
	}
	return out
}

// elementsOf returns the slice that has the element of which e is a part, or nil.
func elementsOf(info *types.Info, e ast.Expr) ast.Expr {
	for {
		switch x := ast.Unparen(e).(type) {
		case *ast.SelectorExpr:
			e = x.X
		case *ast.IndexExpr:
			if t := info.TypeOf(x.X); t != nil {
				if _, ok := t.Underlying().(*types.Slice); ok {
					return x.X
				}
			}
			e = x.X
		default:
			return nil
		}
	}
}

// listVariable returns the variable from whose memory the slice e comes, or nil.
func listVariable(info *types.Info, e ast.Expr) types.Object {
	for e != nil {
		switch x := ast.Unparen(e).(type) {
		case *ast.Ident:
			return info.ObjectOf(x)
		case *ast.SliceExpr:
			e = x.X
		case *ast.CallExpr:
			g := staticFunction(info, callee(x))
			switch {
			case len(x.Args) == 0:
				return nil
			case builtinName(info, x) == "append", info.Types[x.Fun].IsType():
			case g != nil && g.Pkg() != nil && g.Pkg().Path() == "slices" && slices.Contains([]string{"Clip", "Compact", "CompactFunc", "Delete", "DeleteFunc", "Grow", "Insert", "Replace"}, g.Name()):
			default:
				return nil
			}
			e = x.Args[0]
		default:
			return nil
		}
	}
	return nil
}

// changesList reports whether v is a function of the module that changes a list
// of its caller.
func (u *copyUnit) changesList(v *functionValue) bool {
	return v.code.fn != nil && v.code.lit == nil && sameModule(u.pkg.pkg, v.code.fn.Pkg()) && len(u.c.table.changedLists(v.code.fn)) != 0
}

// listName says that a parameter of code that goes inline is a variable of the
// code around it.
type listName struct {
	state    stateRef // the struct with the variable, see shared_state.go
	variable *types.Var
	// path makes the expression for a field, if it is one. Follows says that a
	// pointer leads to the field.
	path    func(token.Pos) ast.Expr
	follows bool
}

func (n *listName) isField() bool { return n != nil && n.path != nil }

// sameList returns the variable of u that the slice parameter p can stand for,
// because neither gets another value while the code of the parameter runs.
func (u *copyUnit) sameList(code *functionCode, p types.Object, call *ast.CallExpr, e ast.Expr) *listName {
	if !u.c.more.lists || p == nil || code.lit != nil || code.decl == nil {
		return nil
	}
	uses := code.src.variableUses(code.decl)
	if _, ok := p.Type().Underlying().(*types.Slice); !ok || uses.assigned[p] != 1 || uses.shared[p] {
		return nil
	}
	t := p.Type()
	if len(code.subst) != 0 {
		t = substitute(t, code.subst)
	}
	if name := u.listAt(e, t); name != nil {
		return name
	}
	return u.listField(code, call, e, t)
}

// listField is sameList for a field such as b.items. The code cannot set the
// field if nothing else that it gets can lead to the struct.
func (u *copyUnit) listField(code *functionCode, call *ast.CallExpr, e ast.Expr, t types.Type) *listName {
	info := u.src.info
	if t == nil || !isPath(info, e) || isIdent(ast.Unparen(e)) || !types.Identical(t, u.typ(info.TypeOf(e), e.Pos())) {
		return nil
	}
	args := slices.Clone(call.Args)
	if x, ok := callee(call).(*ast.SelectorExpr); ok && info.Selections[x] != nil {
		args = append(args, x.X)
	}
	if slices.ContainsFunc(args, func(a ast.Expr) bool { return a != e && leadsOn(u.typ(info.TypeOf(a), a.Pos())) }) {
		return nil
	}
	name := &listName{}
	for x := ast.Unparen(e); ; {
		sel, ok := x.(*ast.SelectorExpr)
		if !ok {
			v, ok := info.Uses[x.(*ast.Ident)].(*types.Var)
			if !ok || !u.around(v) {
				return nil
			}
			break
		}
		name.follows = name.follows || info.Selections[sel].Indirect()
		x = ast.Unparen(sel.X)
	}
	name.path = func(token.Pos) ast.Expr { return u.expr(e) }
	return name
}

// lentLists finds the variables that body passes to functions that change their
// elements.
func (u *copyUnit) lentLists(body *ast.BlockStmt) []types.Object {
	var out []types.Object
	ast.Inspect(body, func(n ast.Node) bool {
		x, ok := n.(*ast.CallExpr)
		if !ok {
			return true
		}
		if g := staticFunction(u.src.info, callee(x)); g == nil || !sameModule(u.pkg.pkg, g.Pkg()) {
			return true
		}
		for _, e := range u.c.table.changedArguments(u.src.info, x) {
			if id, ok := ast.Unparen(e).(*ast.Ident); ok && u.src.info.Uses[id] != nil {
				out = append(out, u.src.info.Uses[id])
			}
		}
		return true
	})
	return out
}

// listAt returns the variable e if it has the type t and nothing has its address.
func (u *copyUnit) listAt(e ast.Expr, t types.Type) *listName {
	id, ok := ast.Unparen(e).(*ast.Ident)
	if !ok || t == nil {
		return nil
	}
	o, ok := u.src.info.Uses[id].(*types.Var)
	if !ok || !u.around(o) || u.uses.shared[o] || u.known[o] != nil || u.refs[o] != nil || u.splits[o] != nil || u.texts[o] != nil || u.values[o] != nil || !types.Identical(t, u.typ(o.Type(), e.Pos())) {
		return nil
	}
	if name := u.names[o]; name.isField() {
		return name
	}
	if ref := u.states[o]; ref.state != nil {
		if ref.field == nil {
			ref.field = o
		}
		return &listName{state: ref}
	}
	return &listName{variable: u.variable(o)}
}

// ownLists makes a copy of each list that a rule gets and changes, and returns the
// statements for the start of the rule.
func (u *copyUnit) ownLists(f *types.Func) []ast.Stmt {
	var out []ast.Stmt
	for _, p := range u.c.table.ownChanges(f) {
		pos := p.Pos()
		from := u.variable(p)
		own := types.NewVar(pos, u.pkg.pkg, p.Name(), from.Type())
		list := u.c.builtin("append(r, r...)", pos, u.c.null(from.Type(), pos), u.c.use(from, pos))
		list.Ellipsis = pos
		both := types.NewTuple(types.NewParam(token.NoPos, nil, "", from.Type()), types.NewParam(token.NoPos, nil, "", types.NewSlice(from.Type().Underlying().(*types.Slice).Elem())))
		fun := u.c.info.Types[list.Fun]
		fun.Type = types.NewSignatureType(nil, nil, nil, both, types.NewTuple(types.NewParam(token.NoPos, nil, "", from.Type())), true)
		u.c.info.Types[list.Fun], u.c.info.Types[list] = fun, types.TypeAndValue{Type: from.Type()}
		// The rule has no such copy, so the new list is nil only if the old one is.
		u.c.table.keepsNil[list.Lparen] = true
		u.define(p, own)
		out = append(out, u.c.assignment(own, list, token.DEFINE, pos))
	}
	return out
}

// ownChanges lists the parameters of a rule that it changes and that have memory
// of their own.
func (t *sourceTable) ownChanges(f *types.Func) []*types.Var {
	params := f.Signature().Params()
	own, changed := ownLists(params), t.changedLists(f)
	var out []*types.Var
	for i := range params.Len() {
		if own[i] && changed[params.At(i)] {
			out = append(out, params.At(i))
		}
	}
	return slices.Clip(out)
}

// listRoot tries copies that have the code of functions that change a list, and
// for a rule also copies of the lists that it gets. It returns nil if none helps.
// A rule without such a function needs copies only if err, which says why f has
// no model, is about its own stores.
func (g *graph) listRoot(f *ssa.Function, args []types.Type, err error) *Program {
	obj, ok := f.Object().(*types.Func)
	if !ok || g.errors.sources == nil || g.linked || g.unknown != nil || g.owned {
		return nil
	}
	r := g.errors.sources.reason(obj)
	owned := g.rule && len(g.errors.sources.ownChanges(obj)) != 0
	about := func(p string) bool { return strings.Contains(err.Error(), p) }
	if !r.changed && !(owned && slices.ContainsFunc([]string{"something else may reach", "may have overwritten", "store to "}, about)) {
		return nil
	}
	// A copy can inline a helper that changes a slice. Skip that work in
	// scans when the failure concerns an unknown method, a nil comparison,
	// an unsupported field or a store to one. A rule can supply more context.
	if !g.rule && (about(unknownTypes) || about(nilSlice) || about("is not modeled") ||
		about("unsupported local storage or address use") && about(" = ")) {
		return nil
	}
	if args == nil {
		args = defaultArguments(obj.Signature())
	}
	for _, more := range []moreCopies{{}, {writes: true}, {flat: true}, {flat: true, writes: true}} {
		if more.flat && !r.lends || more.writes && !r.writes {
			continue
		}
		more.lists, more.owned = r.changed, owned
		if p, _ := g.lastCopy(f, more, args); p != nil && !p.changesInput() {
			return p
		}
	}
	return nil
}

// changesInput reports whether p overwrites elements of a list that it gets. The
// copies here never need that: a rule does it in its own list, and another
// function would have a model that misses what its caller sees.
func (p *Program) changesInput() bool {
	s, err := p.sliceSummary(map[*Program]*sliceSummary{})
	return err != nil || slices.Contains(slices.Collect(maps.Values(s.extends)), true)
}

// readsList reports whether e is a slice, whose elements a call can change.
func (u *copyUnit) readsList(e ast.Expr) bool {
	_, ok := u.typ(u.src.info.TypeOf(e), e.Pos()).Underlying().(*types.Slice)
	return ok
}

// secondName reports whether s is a := b and both are always the same slice. The
// copy then uses the variable of b for a.
func (u *copyUnit) secondName(s ast.Stmt) bool {
	x, ok := s.(*ast.AssignStmt)
	if !ok || !u.c.more.lists || x.Tok != token.DEFINE || len(x.Lhs) != 1 || len(x.Rhs) != 1 {
		return false
	}
	id, ok := ast.Unparen(x.Rhs[0]).(*ast.Ident)
	to := u.src.info.Defs[x.Lhs[0].(*ast.Ident)]
	if !ok || to == nil || u.uses.assigned[to] != 1 || u.uses.shared[to] || u.states[to].state != nil || u.uses.assigned[u.src.info.Uses[id]] != 1 {
		return false
	}
	if _, ok := to.Type().Underlying().(*types.Slice); !ok {
		return false
	}
	name := u.listAt(id, u.typ(to.Type(), to.Pos()))
	if name == nil {
		return false
	}
	u.rename(to, name)
	return true
}

// rename uses the variable that name has for o from here on.
func (u *copyUnit) rename(o types.Object, name *listName) {
	u.names[o] = name
	if name.path != nil {
		return // ident uses the field.
	}
	if name.variable != nil {
		u.vars[o] = name.variable
		if u.origin[name.variable] == nil {
			u.origin[name.variable] = o
		}
	} else {
		u.states[o] = name.state
	}
}
