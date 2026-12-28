package core

import (
	"errors"
	"go/ast"
	"go/token"
	"go/types"
	"slices"

	"golang.org/x/tools/go/ssa"
)

// The body of a generic function names its types only through type parameters.
// The older models handle that for numbers, texts and the like. For any other
// type argument, and for methods of generic types, Vergo copies the function with
// the type arguments in place of the parameters. See function_copies.go.

// typeParameters returns the type parameters of f, or of its receiver.
func typeParameters(f *types.Func) []*types.TypeParam {
	return signatureParameters(f.Origin().Signature())
}

func signatureParameters(sig *types.Signature) []*types.TypeParam {
	return slices.Concat(slices.Collect(sig.RecvTypeParams().TypeParams()), slices.Collect(sig.TypeParams().TypeParams()))
}

func genericReceiver(f *types.Func) bool {
	return f.Origin().Signature().RecvTypeParams().Len() != 0
}

// copiedGeneric reports whether calls of f can become calls of a copy. Lowering
// has its own model of the others.
func copiedGeneric(f *types.Func) bool {
	if len(typeParameters(f)) == 0 || f.Pkg() == nil {
		return false
	}
	switch f.Pkg().Path() {
	case "errors", "unique", "sync", "sync/atomic", "iter":
		return false
	}
	return true
}

func (c *copier) instantiates(code *functionCode) bool {
	return c.generic && code.fn != nil && code.decl != nil && len(code.targs) != 0 && copiedGeneric(code.fn)
}

func substitution(params []*types.TypeParam, args []types.Type) map[*types.TypeParam]types.Type {
	if len(params) == 0 || len(params) != len(args) {
		return nil
	}
	out := map[*types.TypeParam]types.Type{}
	for i, p := range params {
		out[p] = args[i]
	}
	return out
}

// receiverArguments returns the type arguments of a receiver type.
func receiverArguments(t types.Type) []types.Type {
	if ptr, ok := types.Unalias(t).(*types.Pointer); ok {
		t = ptr.Elem()
	}
	if named, ok := types.Unalias(t).(*types.Named); ok {
		return slices.Collect(named.TypeArgs().Types())
	}
	return nil
}

// fieldOf selects a field of t, an instance of the type that field belongs to.
func (c *copier) fieldOf(t types.Type, field *types.Var, index []int, pos token.Pos) *types.Selection {
	pkg := types.NewPackage(field.Pkg().Path(), field.Pkg().Name())
	pkg.Scope().Insert(types.NewVar(token.NoPos, pkg, "owner", t))
	e := &ast.SelectorExpr{X: ast.NewIdent("owner"), Sel: ast.NewIdent(field.Name())}
	info := &types.Info{Selections: map[*ast.SelectorExpr]*types.Selection{}}
	if err := types.CheckExpr(c.fset, pkg, token.NoPos, e, info); err != nil || info.Selections[e] == nil || !slices.Equal(info.Selections[e].Index(), index) {
		panic(copyError{pos: pos, msg: "unsupported generic field " + field.Name()})
	}
	return info.Selections[e]
}

// defaultArguments returns the type arguments that scan tries for a function
// whose caller is unknown, or nil if Vergo finds none that the function allows.
func defaultArguments(sig *types.Signature) []types.Type {
	params := signatureParameters(sig)
	if len(params) == 0 {
		return nil
	}
	if args := specialize(len(params)); sig.RecvTypeParams().Len() == 0 && allowed(params, args) {
		return args
	}
	args := make([]types.Type, len(params))
	by := map[*types.TypeParam]types.Type{}
	// A constraint such as ~[]E depends on the parameters after it.
	for i := len(params) - 1; i >= 0; i-- {
		tries := []types.Type{types.Typ[types.Uint64], types.Typ[types.Int], types.Typ[types.String], types.Typ[types.Float64]}
		if constraint, ok := params[i].Constraint().Underlying().(*types.Interface); ok {
			for t := range constraint.EmbeddedTypes() {
				if union, ok := t.(*types.Union); ok {
					t = union.Term(0).Type()
				}
				if t = substitute(t, by); t != nil {
					tries = append(tries, t)
				}
			}
		}
		for _, t := range tries {
			by[params[i]] = t
			if satisfies(t, params[i], by) {
				args[i] = t
				break
			}
		}
		if args[i] == nil {
			return nil
		}
	}
	if !allowed(params, args) {
		return nil
	}
	return args
}

func allowed(params []*types.TypeParam, args []types.Type) bool {
	by := substitution(params, args)
	return by != nil && !slices.ContainsFunc(params, func(p *types.TypeParam) bool { return !satisfies(by[p], p, by) })
}

// satisfies reports whether t meets the constraint of p.
func satisfies(t types.Type, p *types.TypeParam, by map[*types.TypeParam]types.Type) bool {
	constraint, ok := p.Constraint().Underlying().(*types.Interface)
	if !ok {
		return false
	}
	if constraint.NumMethods() != 0 {
		return false // Only the caller knows a type with these methods.
	}
	for e := range constraint.EmbeddedTypes() {
		if inner, ok := e.Underlying().(*types.Interface); ok {
			if inner.NumMethods() != 0 || !types.Satisfies(t, inner) {
				return false
			}
			continue
		}
		terms := []*types.Term{types.NewTerm(false, e)}
		if union, ok := e.(*types.Union); ok {
			terms = slices.Collect(union.Terms())
		}
		if !slices.ContainsFunc(terms, func(term *types.Term) bool {
			want := substitute(term.Type(), by)
			return want != nil && (types.Identical(t, want) || term.Tilde() && types.Identical(t.Underlying(), want.Underlying()) || types.IsInterface(want) && types.Satisfies(t, want.Underlying().(*types.Interface)))
		}) {
			return false
		}
	}
	return !constraint.IsComparable() || types.Comparable(t)
}

// plainType reports whether t means the same in every function, so that its
// name can be the name of a model.
func plainType(t types.Type) bool {
	switch x := types.Unalias(t).(type) {
	case *types.Basic:
		return true
	case *types.Named:
		return packageType(x)
	case *types.Pointer:
		return plainType(x.Elem())
	case *types.Slice:
		return plainType(x.Elem())
	case *types.Array:
		return plainType(x.Elem())
	case *types.Map:
		return plainType(x.Key()) && plainType(x.Elem())
	case *types.Interface:
		return x.Empty()
	case *types.Struct:
		return x.NumFields() == 0
	}
	return false
}

// copyGeneric lowers a copy of f without type parameters. err says why f itself
// has no model. It stays the answer if the copy fails for the same reason.
func (g *graph) copyGeneric(f *ssa.Function, err error, args []types.Type) (*Program, error) {
	obj, ok := f.Object().(*types.Func)
	if !ok || args != nil && !instantiates(obj, args) {
		return nil, err
	}
	if args == nil {
		args = defaultArguments(obj.Signature())
	}
	other, elements, problem := g.specialized(f, true, args)
	var held lockError
	if errors.As(problem, &held) {
		return nil, problem
	}
	var op *instructionError
	if errors.As(problem, &op) && op.feature == FeatureSlice {
		return nil, problem // The original gives no reason that is about the sort.
	}
	if other == nil || problem != nil {
		return nil, err
	}
	h := g.fresh()
	h.rule, h.copied = g.rule, true
	p, problem := h.direct(other)
	if problem != nil {
		var sort sortError
		var order *instructionError
		original, _ := err.(*instructionError)
		if errors.As(problem, &order) && order.feature == FeatureRangeMap && (original == nil || original.feature != FeatureRangeMap) {
			return nil, problem // The original stops inside the iterators of Go's library.
		}
		if op, ok := err.(*instructionError); ok && !errors.As(problem, &sort) && op.feature != FeatureGeneric && !laterLine(err, problem) {
			return nil, err
		}
		return nil, problem
	}
	if err := elements.check(p, f.Prog.Fset); err != nil {
		return nil, err
	}
	if elements.locks {
		p.Erased |= erasedLocks
	}
	if elements.slices {
		p.Erased |= erasedSlices
	}
	if len(args) != 0 {
		p.TypeArgs = typeNames(args)
	}
	return p, nil
}

// clone copies the end of slices.Clone:
//
//	if s == nil {
//		return nil
//	}
//	return append(S{}, s...)
//
// A model cannot tell a nil slice from an empty one, so it has no answer for the
// condition. Both ways give the elements of s, though, and so does the result
// here, append(nil, s...). It returns nil for any other code.
func (u *copyUnit) clone(list []ast.Stmt) []ast.Stmt {
	if !u.c.generic || u.inside != nil || len(list) != 2 {
		return nil
	}
	test, ok := list[0].(*ast.IfStmt)
	if !ok || test.Init != nil || test.Else != nil || len(test.Body.List) != 1 {
		return nil
	}
	info := u.src.info
	first, ok := test.Body.List[0].(*ast.ReturnStmt)
	last, other := list[1].(*ast.ReturnStmt)
	cond, compares := test.Cond.(*ast.BinaryExpr)
	if !ok || !other || !compares || cond.Op != token.EQL || len(first.Results) != 1 || len(last.Results) != 1 || !info.Types[first.Results[0]].IsNil() || !info.Types[cond.Y].IsNil() {
		return nil
	}
	call, ok := last.Results[0].(*ast.CallExpr)
	if !ok || !call.Ellipsis.IsValid() || builtinName(info, call) != "append" {
		return nil
	}
	empty, ok := call.Args[0].(*ast.CompositeLit)
	from, named := call.Args[1].(*ast.Ident)
	tested, same := cond.X.(*ast.Ident)
	if !ok || len(empty.Elts) != 0 || !named || !same || info.Uses[from] != info.Uses[tested] {
		return nil
	}
	s, ok := info.Uses[from].(*types.Var)
	if !ok || !u.around(s) {
		return nil
	}
	if _, ok := u.typ(s.Type(), s.Pos()).Underlying().(*types.Slice); !ok {
		return nil
	}
	n := &ast.CallExpr{Fun: u.expr(call.Fun), Lparen: call.Lparen, Args: []ast.Expr{u.expr(first.Results[0]), u.expr(from)}, Ellipsis: call.Ellipsis, Rparen: call.Rparen}
	u.retype(call, n)
	return []ast.Stmt{&ast.ReturnStmt{Return: last.Return, Results: []ast.Expr{n}}}
}

func builtinName(info *types.Info, c *ast.CallExpr) string {
	if id, ok := ast.Unparen(c.Fun).(*ast.Ident); ok {
		if b, ok := info.Uses[id].(*types.Builtin); ok {
			return b.Name()
		}
	}
	return ""
}

// choosesText reports whether c is min or max for strings that the compiler
// does not know.
func choosesText(info *types.Info, c *ast.CallExpr) bool {
	name := builtinName(info, c)
	return (name == "min" || name == "max") && info.Types[c].Value == nil && isText(info.TypeOf(c))
}

func isText(t types.Type) bool {
	b, ok := t.Underlying().(*types.Basic)
	return ok && b.Info()&types.IsString != 0
}

// choose copies min or max for strings as a call of
//
//	func min(a, b T) T {
//		if b < a {
//			return b
//		}
//		return a
//	}
func (u *copyUnit) choose(x *ast.CallExpr) ast.Expr {
	name := builtinName(u.src.info, x)
	if !u.c.generic || name != "min" && name != "max" || u.src.info.Types[x].Value != nil {
		return nil
	}
	t := u.typ(u.src.info.TypeOf(x), x.Pos())
	if !isText(t) {
		return nil
	}
	op := token.LSS
	if name == "max" {
		op = token.GTR
	}
	out := u.expr(x.Args[0])
	for _, arg := range x.Args[1:] {
		fn := u.c.use(u.c.chooser(u.pkg, u.src, u.decl, name, op, t), x.Pos())
		out = &ast.CallExpr{Fun: fn, Lparen: x.Lparen, Args: []ast.Expr{out, u.expr(arg)}, Rparen: x.Rparen}
		u.c.info.Types[out] = types.TypeAndValue{Type: t}
	}
	return out
}

func (c *copier) chooser(pkg *copyPackage, src *packageSource, from *ast.FuncDecl, name string, op token.Token, t types.Type) *types.Func {
	key := pkg.pkg.Path() + "." + name + c.typeKey(t)
	if fn := c.choosers[key]; fn != nil {
		return fn
	}
	pos := from.Pos()
	a, b := types.NewParam(pos, pkg.pkg, "a", t), types.NewParam(pos, pkg.pkg, "b", t)
	result := types.NewParam(pos, pkg.pkg, "", t)
	fn := types.NewFunc(pos, pkg.pkg, pkg.unique(name+"Text"), types.NewSignatureType(nil, nil, nil, types.NewTuple(a, b), types.NewTuple(result), false))
	c.choosers[key] = fn
	word := func() *ast.Ident { return &ast.Ident{NamePos: pos, Name: "_"} }
	back := func(v *types.Var) ast.Stmt { return &ast.ReturnStmt{Return: pos, Results: []ast.Expr{c.use(v, pos)}} }
	cond := &ast.BinaryExpr{X: c.use(b, pos), OpPos: pos, Op: op, Y: c.use(a, pos)}
	c.info.Types[cond] = types.TypeAndValue{Type: types.Typ[types.Bool]}
	c.add(pkg, src, from, &ast.FuncDecl{
		Name: c.definition(fn),
		Type: &ast.FuncType{
			Func:    pos,
			Params:  &ast.FieldList{Opening: pos, List: []*ast.Field{{Names: []*ast.Ident{c.definition(a), c.definition(b)}, Type: word()}}, Closing: pos},
			Results: &ast.FieldList{List: []*ast.Field{{Type: word()}}},
		},
		Body: &ast.BlockStmt{Lbrace: pos, List: []ast.Stmt{&ast.IfStmt{If: pos, Cond: cond, Body: &ast.BlockStmt{Lbrace: pos, List: []ast.Stmt{back(b)}, Rbrace: pos}}, back(a)}, Rbrace: pos},
	})
	return fn
}

// instantiated returns sig with type arguments in place of the type parameters
// of the function or of its receiver. It returns nil if sig has none, or if the
// arguments do not fit.
func instantiated(sig *types.Signature, args []types.Type) *types.Signature {
	params := signatureParameters(sig)
	if args == nil {
		args = defaultArguments(sig)
	}
	by := substitution(params, args)
	if by == nil {
		return nil
	}
	out, ok := substitute(types.NewSignatureType(nil, nil, nil, sig.Params(), sig.Results(), sig.Variadic()), by).(*types.Signature)
	if !ok {
		return nil
	}
	recv := sig.Recv()
	if recv != nil {
		t := substitute(recv.Type(), by)
		if t == nil {
			return nil
		}
		recv = types.NewVar(recv.Pos(), recv.Pkg(), recv.Name(), t)
	}
	return types.NewSignatureType(recv, nil, nil, out.Params(), out.Results(), sig.Variadic())
}

// instantiates reports whether f, or its receiver, can have these type arguments.
func instantiates(f *types.Func, args []types.Type) bool {
	var generic types.Type = f.Signature()
	if len(typeParameters(f)) != len(args) {
		return false
	}
	if genericReceiver(f) {
		t := f.Signature().Recv().Type()
		if ptr, ok := types.Unalias(t).(*types.Pointer); ok {
			t = ptr.Elem()
		}
		generic = types.Unalias(t).(*types.Named).Origin()
	}
	_, err := types.Instantiate(nil, generic, args, true)
	return err == nil
}
