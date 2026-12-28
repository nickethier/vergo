package core

import (
	"fmt"
	"go/ast"
	"go/token"
	"go/types"
	"slices"
	"strings"

	"golang.org/x/tools/go/ast/astutil"
	"golang.org/x/tools/go/packages"
)

// change is one way to take a blocker out of the code.
type change struct {
	// apply changes the syntax and returns the name of the hole that it makes, if
	// it makes one.
	apply func() string
	// skipped lists the functions of the module whose calls disappear.
	skipped []*types.Func
	// follows is set if the code uses a variable that lost its value to an
	// earlier change.
	follows bool
	// at is the place of the code, if the error does not say it.
	at token.Pos
}

// changes lists the ways to take out the code at f, from the smallest to the
// largest.
func (s *search) changes(t *target, f errorFrame) []change {
	src, ok := s.files[f.at.Filename]
	if !ok {
		return nil
	}
	file := src.p.Fset.File(src.file.Package)
	if file == nil || f.at.Line > file.LineCount() {
		return nil
	}
	pos := file.LineStart(f.at.Line) + token.Pos(f.at.Column-1)
	path := pathTo(src.file, pos)
	if t.p == src.p && t.decl.Body != nil && within(t.decl.Body, pos) {
		path = pathTo(t.decl, pos) // It can be a declaration that a search made.
	}
	if len(path) == 0 {
		return nil
	}
	e := &editor{s, src.p, path[len(path)-1]}
	for i, n := range path {
		// The first statement of a case has a form of its own.
		if c, ok := n.(*ast.CommClause); ok && i > 0 && path[i-1] == ast.Node(c.Comm) {
			path = path[i+2:] // the select statement
			break
		}
	}
	var out []change
	for i, n := range path[:len(path)-1] {
		parent := path[i+1]
		if x, ok := n.(ast.Expr); ok {
			if e.replaceable(x, parent) {
				out = append(out, e.expression(x))
			}
			continue
		}
		if st, ok := n.(ast.Stmt); ok {
			out = append(out, e.statement(st, path[i:])...)
			break
		}
		if spec, ok := n.(*ast.ValueSpec); ok {
			if g, ok := parent.(*ast.GenDecl); ok && len(path) > i+2 {
				if d, ok := path[i+2].(*ast.DeclStmt); ok {
					out = append(out, e.declared(d, g, spec)...)
				}
			}
			break
		}
	}
	for _, o := range e.variables(path[0]) {
		out = append(out, e.withoutVariable(o))
	}
	return out
}

// pathTo returns the innermost node whose instruction has position pos, and the
// nodes around it up to the declaration.
func pathTo(root ast.Node, pos token.Pos) []ast.Node {
	var best, stack []ast.Node
	var exact bool
	ast.Inspect(root, func(n ast.Node) bool {
		if n == nil {
			stack = stack[:len(stack)-1]
			return true
		}
		if n != root && (n.Pos() > pos || n.End() < pos) {
			return false
		}
		stack = append(stack, n)
		if at := ownPosition(n); at == pos || !exact && n.Pos() == pos {
			exact = exact || at == pos
			best = slices.Clone(stack)
		}
		return true
	})
	slices.Reverse(best)
	if n := len(best); n != 0 {
		if _, ok := best[n-1].(*ast.File); ok {
			best = best[:n-1]
		}
	}
	return best
}

// ownPosition is the position that SSA gives the instruction for n.
func ownPosition(n ast.Node) token.Pos {
	switch n := n.(type) {
	case *ast.CallExpr:
		return n.Lparen
	case *ast.BinaryExpr:
		return n.OpPos
	case *ast.UnaryExpr:
		return n.OpPos
	case *ast.StarExpr:
		return n.Star
	case *ast.SelectorExpr:
		return n.Sel.Pos()
	case *ast.IndexExpr:
		return n.Lbrack
	case *ast.SliceExpr:
		return n.Lbrack
	case *ast.TypeAssertExpr:
		return n.Lparen
	case *ast.CompositeLit:
		return n.Lbrace
	case *ast.FuncLit:
		return n.Type.Func
	case *ast.KeyValueExpr:
		return n.Colon
	case *ast.AssignStmt:
		return n.TokPos
	case *ast.IncDecStmt:
		return n.TokPos
	case *ast.SendStmt:
		return n.Arrow
	case *ast.RangeStmt, *ast.GoStmt, *ast.DeferStmt, *ast.SelectStmt, *ast.ReturnStmt:
		return n.Pos()
	}
	return token.NoPos
}

// editor changes one declaration.
type editor struct {
	s    *search
	p    *packages.Package
	decl ast.Node
}

func (e *editor) info() *types.Info { return e.p.TypesInfo }

// swap puts new in the place of old.
func (e *editor) swap(old, new ast.Node) {
	put := func(old, new ast.Node) {
		astutil.Apply(e.decl, func(c *astutil.Cursor) bool {
			if c.Node() == old {
				c.Replace(new)
				return false
			}
			return true
		}, nil)
	}
	put(old, new)
	e.s.undo = append(e.s.undo, func() { put(new, old) })
}

// isValue reports whether x is evaluated when the code runs.
func (e *editor) isValue(x ast.Expr) bool {
	tv, ok := e.info().Types[x]
	if !ok || tv.Value != nil || !tv.IsValue() || tv.IsNil() {
		return false
	}
	return true
}

func (e *editor) replaceable(x ast.Expr, parent ast.Node) bool {
	if !e.isValue(x) {
		return false
	}
	switch x := x.(type) {
	case *ast.ParenExpr:
		return false // The expression inside is the same.
	case *ast.KeyValueExpr:
		return false
	case *ast.Ident:
		if _, ok := e.info().Uses[x].(*types.Var); !ok {
			return false
		}
	}
	tv := e.info().Types[x]
	switch p := parent.(type) {
	case *ast.CallExpr:
		if ast.Unparen(p.Fun) == x {
			return false
		}
	case *ast.UnaryExpr:
		return p.Op != token.AND
	case *ast.SelectorExpr, *ast.IndexExpr, *ast.SliceExpr:
		return !tv.Addressable() || !holdsMemory(tv.Type)
	case *ast.AssignStmt:
		return !slices.Contains(p.Lhs, x)
	case *ast.IncDecStmt:
		return false
	case *ast.RangeStmt:
		return p.X == x
	case *ast.KeyValueExpr:
		return p.Value == x
	}
	return true
}

// holdsMemory reports whether an operation on a variable of type t can work on
// the memory of the variable itself.
func holdsMemory(t types.Type) bool {
	switch t.Underlying().(type) {
	case *types.Pointer, *types.Slice, *types.Map, *types.Basic, *types.Interface:
		return false
	}
	return true
}

// hole returns a call that stands for old. It has the given results.
func (e *editor) hole(old ast.Node, result types.Type, args []ast.Expr) (*ast.CallExpr, string) {
	s := e.s
	s.count++
	name := fmt.Sprintf("hole%d_", s.count)
	var results []*types.Var
	switch t := result.(type) {
	case nil:
	case *types.Tuple:
		for v := range t.Variables() {
			results = append(results, types.NewVar(old.Pos(), s.holes, "", v.Type()))
		}
	default:
		results = append(results, types.NewVar(old.Pos(), s.holes, "", t))
	}
	var params []*types.Var
	for _, a := range args {
		params = append(params, types.NewVar(old.Pos(), s.holes, "", e.info().TypeOf(a)))
	}
	sig := types.NewSignatureType(nil, nil, nil, types.NewTuple(params...), types.NewTuple(results...), false)
	f := types.NewFunc(old.Pos(), s.holes, name, sig)
	s.holes.Scope().Insert(f)
	if hosts := s.holes.Imports(); !slices.Contains(hosts, e.p.Types) {
		s.holes.SetImports(append(hosts, e.p.Types))
	}
	text := "the code taken out"
	if x, ok := old.(ast.Expr); ok {
		text = types.ExprString(x)
		for name, inner := range s.texts {
			text = strings.ReplaceAll(text, name+"()", inner)
		}
		if len(text) > 40 {
			text = "(...)"
		}
	}
	s.texts[name] = text
	at := ownPosition(old)
	if !at.IsValid() {
		at = old.Pos()
	}
	id := &ast.Ident{NamePos: old.Pos(), Name: name}
	call := &ast.CallExpr{Fun: id, Lparen: at, Args: args, Rparen: max(old.End()-1, at)}
	info := e.info()
	info.Uses[id] = f
	info.Types[id] = valueOf(info, sig)
	if result == nil {
		result = types.NewTuple()
	}
	info.Types[call] = valueOf(info, result)
	return call, name
}

// valueOf describes a value of type t. Only package types can make one from
// nothing.
func valueOf(info *types.Info, t types.Type) types.TypeAndValue {
	for x, tv := range info.Types {
		if _, ok := x.(*ast.BinaryExpr); ok && tv.IsValue() && tv.Value == nil {
			tv.Type = t
			return tv
		}
	}
	for _, tv := range info.Types {
		if tv.IsValue() && !tv.IsNil() {
			tv.Type, tv.Value = t, nil
			return tv
		}
	}
	return types.TypeAndValue{Type: t}
}

// calls returns the outermost calls in n that produce one value, and the
// functions of the module that n uses but not through them. If all is set, it
// returns no calls.
func (e *editor) calls(n ast.Node, all bool) (args []ast.Expr, skipped []*types.Func, follows bool) {
	ast.Inspect(n, func(m ast.Node) bool {
		switch x := m.(type) {
		case *ast.FuncLit:
			return all
		case *ast.CallExpr:
			if m == n || all || !e.isValue(x) {
				break
			}
			if _, tuple := e.info().TypeOf(x).(*types.Tuple); tuple {
				break
			}
			args = append(args, x)
			return false
		case *ast.Ident:
			o := e.info().Uses[x]
			follows = follows || o != nil && e.s.lost[o]
			if f, ok := o.(*types.Func); ok && e.s.ours(f) {
				skipped = append(skipped, f.Origin())
			}
		}
		return true
	})
	return args, skipped, follows
}

func (s *search) ours(f *types.Func) bool {
	if f.Pkg() == nil || f.Signature().Recv() != nil && types.IsInterface(f.Signature().Recv().Type()) {
		return false
	}
	return sameModule(f.Pkg(), s.root.Types)
}

func (e *editor) expression(x ast.Expr) change {
	args, skipped, follows := e.calls(x, false)
	return change{skipped: skipped, follows: follows, apply: func() string {
		hole, name := e.hole(x, e.info().TypeOf(x), args)
		e.swap(x, hole)
		return name
	}}
}

func (e *editor) statement(st ast.Stmt, path []ast.Node) []change {
	_, skipped, follows := e.calls(st, true)
	var out []change
	add := func(f func() (ast.Stmt, string)) {
		out = append(out, change{skipped: skipped, follows: follows, apply: func() string {
			next, name := f()
			e.swap(st, next)
			return name
		}})
	}
	// evaluate keeps the calls of the statement.
	evaluate := func(vars []*ast.Ident) {
		args, _, _ := e.calls(st, false)
		if len(args) == 0 {
			return
		}
		if len(args) == 1 {
			if s, ok := st.(*ast.ExprStmt); ok && s.X == args[0] {
				if args, _, _ = e.calls(s.X, false); len(args) == 0 {
					return
				}
			}
		}
		add(func() (ast.Stmt, string) {
			hole, name := e.hole(st, nil, args)
			return e.block(st, append(e.declare(vars), &ast.ExprStmt{X: hole})...), name
		})
	}
	switch x := st.(type) {
	case *ast.AssignStmt:
		var vars []*ast.Ident
		for _, l := range x.Lhs {
			if id, ok := l.(*ast.Ident); ok && e.info().Defs[id] != nil {
				vars = append(vars, id)
			}
		}
		if len(vars) == 0 {
			evaluate(nil)
			add(func() (ast.Stmt, string) { return empty(st), "" })
			break
		}
		add(func() (ast.Stmt, string) {
			for _, l := range x.Lhs {
				if id, ok := l.(*ast.Ident); ok && e.info().ObjectOf(id) != nil {
					e.lose(e.info().ObjectOf(id))
				}
			}
			return e.block(st, e.declare(vars)...), ""
		})
	case *ast.ReturnStmt:
		sig := e.around(path)
		if sig == nil || len(x.Results) == 0 || sig.Results().Len() == 0 {
			break
		}
		add(func() (ast.Stmt, string) {
			next := &ast.ReturnStmt{Return: x.Return}
			var name string
			for v := range sig.Results().Variables() {
				var hole *ast.CallExpr
				hole, name = e.hole(x, v.Type(), nil)
				next.Results = append(next.Results, hole)
			}
			return next, name
		})
		add(func() (ast.Stmt, string) {
			next := &ast.ReturnStmt{Return: x.Return}
			var vars []*ast.Ident
			for v := range sig.Results().Variables() {
				id, use := e.fresh(x, v.Type())
				vars, next.Results = append(vars, id), append(next.Results, use)
			}
			return e.block(st, append(e.declare(vars), next)...), ""
		})
	case *ast.RangeStmt:
		var vars []*ast.Ident
		for _, v := range []ast.Expr{x.Key, x.Value} {
			if id, ok := v.(*ast.Ident); ok && e.info().Defs[id] != nil {
				vars = append(vars, id)
			}
		}
		add(func() (ast.Stmt, string) {
			hole, name := e.hole(x, types.Typ[types.Bool], nil)
			list := e.declare(vars)
			if len(vars) != 0 {
				values, _ := e.hole(x, e.variableTypes(vars), nil)
				define := &ast.AssignStmt{Tok: token.DEFINE, TokPos: x.Pos(), Rhs: []ast.Expr{values}}
				for _, id := range vars {
					define.Lhs = append(define.Lhs, id)
				}
				list = []ast.Stmt{define}
			}
			return &ast.ForStmt{For: x.For, Cond: hole, Body: &ast.BlockStmt{Lbrace: x.Body.Lbrace, List: append(list, x.Body), Rbrace: x.Body.Rbrace}}, name
		})
		add(func() (ast.Stmt, string) { return empty(st), "" })
	case *ast.SelectStmt:
		add(func() (ast.Stmt, string) { return e.choice(x, true), "" })
		add(func() (ast.Stmt, string) { return e.choice(x, false), "" })
		add(func() (ast.Stmt, string) { return empty(st), "" })
	case *ast.ExprStmt, *ast.IncDecStmt, *ast.SendStmt, *ast.GoStmt, *ast.DeferStmt:
		if call, ok := st.(*ast.ExprStmt); ok {
			if c, ok := ast.Unparen(call.X).(*ast.CallExpr); ok {
				if id, ok := ast.Unparen(c.Fun).(*ast.Ident); ok && e.info().Uses[id] == types.Universe.Lookup("panic") {
					break // The code after it relies on the panic.
				}
			}
		}
		evaluate(nil)
		add(func() (ast.Stmt, string) { return empty(st), "" })
	}
	return out
}

func empty(st ast.Stmt) ast.Stmt { return &ast.EmptyStmt{Semicolon: st.Pos()} }

func (e *editor) block(st ast.Stmt, list ...ast.Stmt) ast.Stmt {
	return &ast.BlockStmt{Lbrace: st.Pos(), List: list, Rbrace: st.End()}
}

func (e *editor) variableTypes(vars []*ast.Ident) types.Type {
	if len(vars) == 1 {
		return e.info().Defs[vars[0]].Type()
	}
	var out []*types.Var
	for _, id := range vars {
		out = append(out, types.NewVar(id.Pos(), e.p.Types, "", e.info().Defs[id].Type()))
	}
	return types.NewTuple(out...)
}

// declare makes variables that start with their zero values.
func (e *editor) declare(vars []*ast.Ident) []ast.Stmt {
	var out []ast.Stmt
	for _, id := range vars {
		if id.Name == "_" {
			continue
		}
		out = append(out, &ast.DeclStmt{Decl: &ast.GenDecl{TokPos: id.Pos(), Tok: token.VAR, Specs: []ast.Spec{&ast.ValueSpec{Names: []*ast.Ident{id}, Type: ast.NewIdent("_")}}}})
	}
	return out
}

// fresh makes a variable of type t for the place of n, and a use of it.
func (e *editor) fresh(n ast.Node, t types.Type) (declared, use *ast.Ident) {
	v := types.NewVar(n.Pos(), e.p.Types, "result", t)
	declared, use = &ast.Ident{NamePos: n.Pos(), Name: v.Name()}, &ast.Ident{NamePos: n.Pos(), Name: v.Name()}
	info := e.info()
	info.Defs[declared], info.Uses[use] = v, v
	info.Types[use] = valueOf(info, t)
	return declared, use
}

// lose notes that o has no value any more.
func (e *editor) lose(o types.Object) {
	if !e.s.lost[o] {
		e.s.lost[o] = true
		e.s.undo = append(e.s.undo, func() { delete(e.s.lost, o) })
	}
}

// around returns the signature of the function that has the statement path[0].
func (e *editor) around(path []ast.Node) *types.Signature {
	for _, n := range path {
		switch f := n.(type) {
		case *ast.FuncLit:
			sig, _ := e.info().TypeOf(f).(*types.Signature)
			return sig
		case *ast.FuncDecl:
			if o, ok := e.info().Defs[f.Name].(*types.Func); ok {
				return o.Signature()
			}
		}
	}
	return nil
}

// choice turns a select statement into a switch that can take each case. Without
// the operations on channels, the variables that receive have no value.
func (e *editor) choice(x *ast.SelectStmt, operations bool) ast.Stmt {
	out := &ast.SwitchStmt{Switch: x.Select, Body: &ast.BlockStmt{Lbrace: x.Body.Lbrace, Rbrace: x.Body.Rbrace}}
	for i, c := range x.Body.List {
		from := c.(*ast.CommClause)
		to := &ast.CaseClause{Case: from.Case, Colon: from.Colon, Body: from.Body}
		if a, ok := from.Comm.(*ast.AssignStmt); ok && !operations {
			var vars []*ast.Ident
			for _, l := range a.Lhs {
				if id, ok := l.(*ast.Ident); ok && e.info().Defs[id] != nil {
					vars = append(vars, id)
				}
			}
			to.Body = append(e.declare(vars), from.Body...)
		} else if from.Comm != nil && operations {
			to.Body = append([]ast.Stmt{from.Comm}, from.Body...)
		}
		if i != len(x.Body.List)-1 {
			hole, _ := e.hole(from, types.Typ[types.Bool], nil)
			to.List = []ast.Expr{hole}
		}
		out.Body.List = append(out.Body.List, to)
	}
	return out
}

// declared takes out the value of a variable declaration.
func (e *editor) declared(d *ast.DeclStmt, g *ast.GenDecl, spec *ast.ValueSpec) []change {
	if len(spec.Values) == 0 {
		return nil
	}
	_, skipped, follows := e.calls(spec, true)
	return []change{{skipped: skipped, follows: follows, apply: func() string {
		next := *spec
		next.Values = nil
		for _, id := range spec.Names {
			if o := e.info().Defs[id]; o != nil {
				e.lose(o)
			}
		}
		e.swap(spec, &next)
		return ""
	}}}
}

// variables returns the local variables that the instruction for n is about.
func (e *editor) variables(n ast.Node) []types.Object {
	var out []types.Object
	add := func(x ast.Expr) {
		id := storedVariable(e.info(), ast.Unparen(x))
		if id == nil {
			return
		}
		if o, ok := e.info().ObjectOf(id).(*types.Var); ok && !o.IsField() && o.Parent() != e.p.Types.Scope() && within(e.decl, o.Pos()) && !slices.Contains(out, types.Object(o)) {
			out = append(out, o)
		}
	}
	switch x := n.(type) {
	case *ast.AssignStmt:
		for _, l := range x.Lhs {
			add(l)
		}
	case *ast.IncDecStmt:
		add(x.X)
	case *ast.UnaryExpr:
		add(x.X)
	case ast.Expr:
		add(x)
	}
	return out
}

// withoutVariable takes out all code that uses o. What the variable is for the
// compiler then does not matter.
func (e *editor) withoutVariable(o types.Object) change {
	type use struct {
		old  ast.Node
		stmt bool
	}
	var uses []use
	var stack []ast.Node
	covered := func(n ast.Node) bool {
		return slices.ContainsFunc(uses, func(u use) bool { return within(u.old, n.Pos()) })
	}
	ast.Inspect(e.decl, func(n ast.Node) bool {
		if n == nil {
			stack = stack[:len(stack)-1]
			return true
		}
		stack = append(stack, n)
		id, ok := n.(*ast.Ident)
		if !ok || e.info().Uses[id] != o || covered(n) {
			return true
		}
		for i := len(stack) - 1; i > 0; i-- {
			if x, ok := stack[i].(ast.Expr); ok {
				t := e.info().TypeOf(x)
				if e.replaceable(x, stack[i-1]) && t != nil && !types.Identical(t, o.Type()) {
					uses = append(uses, use{x, false})
					return true
				}
				continue
			}
			if st, ok := stack[i].(ast.Stmt); ok {
				uses = append(uses, use{st, true})
			}
			return true
		}
		return true
	})
	var skipped []*types.Func
	for _, u := range uses {
		_, more, _ := e.calls(u.old, true)
		skipped = append(skipped, more...)
	}
	return change{skipped: skipped, apply: func() string {
		name := ""
		for _, u := range uses {
			if u.stmt {
				var vars []*ast.Ident
				if a, ok := u.old.(*ast.AssignStmt); ok {
					for _, l := range a.Lhs {
						if id, ok := l.(*ast.Ident); ok && e.info().Defs[id] != nil {
							vars = append(vars, id)
							e.lose(e.info().Defs[id])
						}
					}
				}
				if _, ok := u.old.(*ast.ReturnStmt); ok {
					continue
				}
				e.swap(u.old, e.block(u.old.(ast.Stmt), e.declare(vars)...))
				continue
			}
			x := u.old.(ast.Expr)
			var hole *ast.CallExpr
			hole, name = e.hole(x, e.info().TypeOf(x), nil)
			e.swap(x, hole)
		}
		return name
	}}
}

// pieces lists ways to take out one statement of the function after the other.
// They are for an error that does not say where the code is.
func (s *search) pieces(t *target) []change {
	e := &editor{s, t.p, t.decl}
	var out []change
	var stack []ast.Node
	ast.Inspect(t.decl.Body, func(n ast.Node) bool {
		if n == nil {
			stack = stack[:len(stack)-1]
			return true
		}
		stack = append(stack, n)
		if st, ok := n.(ast.Stmt); ok {
			path := slices.Clone(stack)
			slices.Reverse(path)
			for _, c := range e.statement(st, append(path, t.decl)) {
				c.at = st.Pos()
				out = append(out, c)
			}
		}
		return true
	})
	return out
}

// withSignature makes t a function without the parameters, the receiver or the
// results that message says have no model. The parameters become variables
// without a value.
func (s *search) withSignature(t *target, message string) bool {
	sig := t.obj.Signature()
	if sig.TypeParams().Len()+sig.RecvTypeParams().Len() != 0 {
		return false
	}
	e := &editor{s, t.p, t.decl}
	_, result, isResult := strings.Cut(message, "unsupported result ")
	_, argument, _ := strings.Cut(message, "unsupported argument ")
	if isResult && slices.ContainsFunc(tupleTypes(sig.Results()), func(t types.Type) bool { return result == t.String() }) {
		s.redeclare(t, e, sig.Params(), t.decl.Type.Params.List, nil, true)
		return true
	}
	fields := slices.Clone(t.decl.Type.Params.List)
	if t.decl.Recv != nil {
		fields = append(slices.Clone(t.decl.Recv.List), fields...)
	}
	var kept []*ast.Field
	var params []*types.Var
	var dropped []*ast.Ident
	found := false
	for i, field := range fields {
		typ := e.info().TypeOf(field.Type)
		if x, ok := field.Type.(*ast.Ellipsis); ok {
			typ = types.NewSlice(e.info().TypeOf(x.Elt))
		}
		if argument == typ.String() || i == 0 && t.decl.Recv != nil && strings.HasSuffix(message, " receiver") {
			found = true
			for _, id := range field.Names {
				if o := e.info().Defs[id]; o != nil {
					dropped = append(dropped, id)
				}
			}
			continue
		}
		kept = append(kept, field)
		for _, id := range field.Names {
			if v, ok := e.info().Defs[id].(*types.Var); ok {
				params = append(params, v)
			} else {
				params = append(params, types.NewParam(id.Pos(), t.p.Types, id.Name, typ))
			}
		}
		if len(field.Names) == 0 {
			params = append(params, types.NewParam(field.Pos(), t.p.Types, "", typ))
		}
	}
	if !found {
		return false
	}
	for _, id := range dropped {
		e.lose(e.info().Defs[id])
	}
	s.redeclare(t, e, types.NewTuple(params...), kept, dropped, false)
	return true
}

// boolResult is the syntax for one result of type bool.
func (e *editor) boolResult(n ast.Node) *ast.FieldList {
	id := &ast.Ident{NamePos: n.Pos(), Name: "bool"}
	info := e.info()
	info.Uses[id] = types.Universe.Lookup("bool")
	for _, tv := range info.Types {
		if tv.IsType() {
			tv.Type = types.Typ[types.Bool]
			info.Types[id] = tv
			break
		}
	}
	return &ast.FieldList{List: []*ast.Field{{Type: id}}}
}

// redeclare declares the body of t again as another function.
func (s *search) redeclare(t *target, e *editor, params *types.Tuple, fields []*ast.Field, dropped []*ast.Ident, noResults bool) {
	sig := t.obj.Signature()
	results, list := sig.Results(), t.decl.Type.Results
	recv := sig.Recv()
	if noResults {
		// It returns some Boolean instead.
		results, list = types.NewTuple(types.NewVar(t.decl.Pos(), t.p.Types, "", types.Typ[types.Bool])), e.boolResult(t.decl)
		var returns []*ast.ReturnStmt
		ast.Inspect(t.decl.Body, func(n ast.Node) bool {
			if r, ok := n.(*ast.ReturnStmt); ok {
				returns = append(returns, r)
			}
			_, literal := n.(*ast.FuncLit)
			return !literal
		})
		for _, r := range returns {
			var args []ast.Expr
			for _, x := range r.Results {
				if call, ok := ast.Unparen(x).(*ast.CallExpr); ok && e.isValue(call) {
					if _, tuple := e.info().TypeOf(call).(*types.Tuple); !tuple {
						args = append(args, call)
						continue
					}
				}
				more, _, _ := e.calls(x, false)
				args = append(args, more...)
			}
			hole, _ := e.hole(r, types.Typ[types.Bool], args)
			e.swap(r, &ast.ReturnStmt{Return: r.Return, Results: []ast.Expr{hole}})
		}
		if recv != nil {
			params = types.NewTuple(append([]*types.Var{recv}, slices.Collect(params.Variables())...)...)
			fields = append(slices.Clone(t.decl.Recv.List), fields...)
		}
	}
	id := &ast.Ident{NamePos: t.decl.Name.Pos(), Name: fmt.Sprintf("%s with another signature %d", t.decl.Name.Name, s.count)}
	s.count++
	obj := types.NewFunc(id.Pos(), t.p.Types, id.Name, types.NewSignatureType(nil, nil, nil, params, results, false))
	info := e.info()
	info.Defs[id] = obj
	body := t.decl.Body
	if len(dropped) != 0 {
		body = &ast.BlockStmt{Lbrace: body.Lbrace, List: append(e.declare(dropped), body), Rbrace: body.Rbrace}
	}
	decl := &ast.FuncDecl{Name: id, Type: &ast.FuncType{Func: t.decl.Type.Func, Params: &ast.FieldList{List: fields}, Results: list}, Body: body}
	before, syntax, original := *t, t.p.Syntax, t.decl.Body
	if noResults {
		t.decl.Body = nil // Its returns do not fit the declaration any more.
	}
	t.p.Syntax = append(slices.Clip(syntax), &ast.File{Package: t.decl.Pos(), Name: ast.NewIdent(t.p.Name), Decls: []ast.Decl{decl}})
	t.decl, t.obj, t.args = decl, obj, nil
	s.undo = append(s.undo, func() {
		*t = before
		t.decl.Body = original
		t.p.Syntax = syntax
		delete(info.Defs, id)
	})
}
