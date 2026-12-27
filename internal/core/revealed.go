package core

import (
	"go/ast"
	"go/token"
	"go/types"
	"slices"
)

// A function that reads data often takes an interface, and asks what is behind it:
//
//	func Decode(r io.Reader) (byte, error) {
//		br, ok := r.(io.ByteReader)
//		if !ok {
//			br = bufio.NewReader(r)
//		}
//		return br.ReadByte()
//	}
//
// A call such as Decode(bytes.NewReader(data)) says which type r has. The copy
// for this call declares r and br as *bytes.Reader, and leaves out the branch
// that Go never takes. After that it is ordinary code that lends a struct.
//
// The type of such a variable in the copy never changes: an assignment of
// anything else is not copied. The interface is never nil, even if the pointer
// in it is.

// hidesPointer reports whether t is an interface through which code calls
// methods. An error has a model of its own.
func hidesPointer(t types.Type) bool {
	if t == nil || !boxedInterfaceType(types.Unalias(t)) || isError(t) {
		return false
	}
	return t.Underlying().(*types.Interface).NumMethods() != 0
}

// revealsIn reports whether a function of p gets a copy for the types behind its
// parameters. In other modules these are the packages that read data.
func revealsIn(from, p *types.Package) bool {
	if p == nil {
		return false
	}
	switch p.Path() {
	case "io", "encoding/binary":
		return true
	}
	return sameModule(from, p)
}

// revealsArgument reports whether a call passes a pointer to a struct as an
// interface.
func revealsArgument(info *types.Info, x *ast.CallExpr) bool {
	sig, ok := info.TypeOf(x.Fun).(*types.Signature)
	if !ok {
		return false
	}
	for i, a := range x.Args {
		if i < sig.Params().Len() && !(sig.Variadic() && i == sig.Params().Len()-1) && hidesPointer(sig.Params().At(i).Type()) && structPointer(info.TypeOf(a)) != nil {
			return true
		}
	}
	return false
}

// revealsConversion is true for io.Reader(p) with a pointer to a struct.
func revealsConversion(info *types.Info, x *ast.CallExpr) bool {
	return info.Types[x.Fun].IsType() && len(x.Args) == 1 && hidesPointer(info.TypeOf(x)) && structPointer(info.TypeOf(x.Args[0])) != nil
}

// behind returns the type of the pointer that the interface e always holds, or
// the type of e itself if that is a pointer to a struct.
func (u *copyUnit) behind(e ast.Expr) types.Type {
	e = ast.Unparen(e)
	info := u.src.info
	if id, ok := e.(*ast.Ident); ok {
		if t := u.revealed[info.Uses[id]]; t != nil {
			return t
		}
	}
	if t := info.TypeOf(e); t != nil && structPointer(t) != nil && !info.Types[e].IsNil() {
		return u.typ(types.Unalias(t), e.Pos())
	}
	switch x := e.(type) {
	case *ast.CallExpr:
		if info.Types[x.Fun].IsType() && hidesPointer(info.TypeOf(x)) {
			return u.behind(x.Args[0])
		}
	case *ast.TypeAssertExpr:
		if x.Type != nil && hidesPointer(info.TypeOf(x)) {
			if t := u.behind(x.X); t != nil && implements(t, info.TypeOf(x)) {
				return t
			}
		}
	}
	return nil
}

func implements(t, i types.Type) bool {
	return types.Implements(t, i.Underlying().(*types.Interface))
}

// pointerIn returns the expression in the source that has the pointer itself.
func (u *copyUnit) pointerIn(e ast.Expr) ast.Expr {
	e = ast.Unparen(e)
	switch x := e.(type) {
	case *ast.CallExpr:
		if u.src.info.Types[x.Fun].IsType() && hidesPointer(u.src.info.TypeOf(x)) {
			return u.pointerIn(x.Args[0])
		}
	case *ast.TypeAssertExpr:
		return u.pointerIn(x.X)
	}
	return e
}

// reveals reports whether a call of v passes an interface with a known type.
func (u *copyUnit) reveals(v *functionValue, e *ast.CallExpr) bool {
	if v.code == nil || v.code.fn == nil || v.code.decl == nil || !revealsIn(u.pkg.pkg, v.code.fn.Pkg()) {
		return false
	}
	params := v.code.sig.Params()
	for i, a := range e.Args {
		if i < params.Len() && !(v.code.sig.Variadic() && i == params.Len()-1) && hidesPointer(params.At(i).Type()) && u.behind(a) != nil {
			return true
		}
	}
	return false
}

// revealSlots are the parameters of a copy for the argument e, a pointer of type
// t that the called function gets as an interface.
func (u *copyUnit) revealSlots(e ast.Expr, t types.Type, from types.Object, code *functionCode, key *string) []slot {
	x := u.argument(u.pointerIn(e), t)
	var out []slot
	if x.part != nil {
		*key += u.c.partKey(x.part)
		out = u.partSlots(x.part, from, code.src, code.decl, e.Pos())
	} else {
		name := "_"
		if from != nil {
			name = from.Name()
		}
		out = []slot{{typ: t, expr: x.expr, stable: x.stable, name: name, set: func(n *copyUnit, v *types.Var) {
			if from != nil {
				n.define(from, v)
			}
		}}}
	}
	set := out[0].set
	out[0].set = func(n *copyUnit, v *types.Var) {
		if from != nil {
			n.reveal(from, t)
		}
		set(n, v)
	}
	return out
}

// reveal says that the variable o of the source always holds a pointer of type t.
func (u *copyUnit) reveal(o types.Object, t types.Type) {
	if u.revealed == nil {
		u.revealed = map[types.Object]types.Type{}
	}
	u.revealed[o] = t
}

// revealedMethod returns the method of the pointer behind x.X.
func (u *copyUnit) revealedMethod(x *ast.SelectorExpr, sel *types.Selection) *functionValue {
	t := u.behind(x.X)
	if t == nil || !hidesPointer(u.src.info.TypeOf(x.X)) {
		return nil
	}
	m := types.NewMethodSet(t).Lookup(sel.Obj().Pkg(), sel.Obj().Name())
	if m == nil || len(m.Index()) != 1 {
		u.fail(x.Pos(), "a method of an embedded struct behind an interface: "+x.Sel.Name)
	}
	f := m.Obj().(*types.Func)
	if !isPointerType(f.Signature().Recv().Type()) || genericReceiver(f) {
		u.fail(x.Pos(), "a method behind an interface that does not take a pointer: "+x.Sel.Name)
	}
	if modeledElsewhere(ownerType(t)) {
		u.fail(x.Pos(), "a method of "+types.TypeString(t, (*types.Package).Name)+" behind an interface")
	}
	c := u.argument(u.pointerIn(x.X), t)
	c.typ = t
	return &functionValue{code: u.c.declared(f, nil, t, x.Pos()), captures: []capture{c}}
}

// revealStmt copies a statement that puts a known pointer into an interface
// variable, or asks for the type behind one.
func (u *copyUnit) revealStmt(s ast.Stmt) ([]ast.Stmt, bool) {
	info := u.src.info
	switch x := s.(type) {
	case *ast.DeclStmt:
		decl := x.Decl.(*ast.GenDecl)
		if decl.Tok != token.VAR || len(decl.Specs) != 1 {
			return nil, false
		}
		spec := decl.Specs[0].(*ast.ValueSpec)
		if len(spec.Names) != 1 || len(spec.Values) != 1 {
			return nil, false
		}
		return u.revealAssign(info.Defs[spec.Names[0]], spec.Names[0], spec.Values[0], token.DEFINE, x.Pos())
	case *ast.AssignStmt:
		if x.Tok != token.DEFINE && x.Tok != token.ASSIGN {
			return nil, false
		}
		if len(x.Lhs) == 1 && len(x.Rhs) == 1 {
			id, ok := ast.Unparen(x.Lhs[0]).(*ast.Ident)
			if !ok {
				return nil, false
			}
			return u.revealAssign(info.ObjectOf(id), id, x.Rhs[0], x.Tok, x.Pos())
		}
		if len(x.Lhs) == 2 && len(x.Rhs) == 1 {
			return u.revealAssert(x)
		}
		for _, e := range x.Lhs {
			if id, ok := ast.Unparen(e).(*ast.Ident); ok && u.revealed[info.Uses[id]] != nil {
				u.fail(x.Pos(), "a parallel assignment to "+id.Name+", which holds a pointer of a known type")
			}
		}
	case *ast.TypeSwitchStmt:
		return u.revealSwitch(x)
	}
	return nil, false
}

func (u *copyUnit) revealAssign(o types.Object, id *ast.Ident, value ast.Expr, tok token.Token, pos token.Pos) ([]ast.Stmt, bool) {
	v, ok := o.(*types.Var)
	if !ok || !u.around(v) || !hidesPointer(v.Type()) || u.states[v].state != nil {
		return nil, false
	}
	have, t := u.revealed[v], u.behind(value)
	if tok != token.DEFINE {
		if have == nil {
			return nil, false
		}
		if t == nil || !types.Identical(have, t) {
			u.fail(pos, id.Name+" gets a value of another type than before")
		}
	}
	if t == nil || u.src.info.Types[value].IsNil() {
		return nil, false
	}
	if u.passed(u.pointerIn(value)) != nil {
		u.fail(pos, "a pointer to a part of a struct kept in "+id.Name)
	}
	x := u.expr(u.pointerIn(value))
	if tok == token.DEFINE {
		u.reveal(v, t)
	}
	return []ast.Stmt{u.assignTo(v, x, tok, pos)}, true
}

// assignTo is v = x or v := x for a variable of the source.
func (u *copyUnit) assignTo(v *types.Var, x ast.Expr, tok token.Token, pos token.Pos) ast.Stmt {
	id := u.c.use(u.variable(v), pos)
	if tok == token.DEFINE {
		id = u.c.definition(u.variable(v))
	}
	return &ast.AssignStmt{Lhs: []ast.Expr{id}, TokPos: pos, Tok: tok, Rhs: []ast.Expr{x}}
}

// asserts says whether a type assertion on a pointer of type t succeeds.
func asserts(t, to types.Type) bool {
	if types.IsInterface(to) {
		return implements(t, to)
	}
	return types.Identical(t, to)
}

// revealAssert copies v, ok := x.(T).
func (u *copyUnit) revealAssert(x *ast.AssignStmt) ([]ast.Stmt, bool) {
	info := u.src.info
	a, ok := ast.Unparen(x.Rhs[0]).(*ast.TypeAssertExpr)
	if !ok || a.Type == nil || !hidesPointer(info.TypeOf(a.X)) {
		return nil, false
	}
	t := u.behind(a.X)
	if t == nil {
		return nil, false
	}
	pointer := u.pointerIn(a.X)
	if _, plain := pointer.(*ast.Ident); !plain {
		u.fail(x.Pos(), "a type assertion on an expression")
	}
	to := u.typ(info.TypeOf(a.Type), a.Pos())
	yes := asserts(t, to)
	target := func(e ast.Expr) (*types.Var, token.Token) {
		id, isIdent := ast.Unparen(e).(*ast.Ident)
		if !isIdent {
			u.fail(e.Pos(), "a type assertion that sets something other than a variable")
		}
		if id.Name == "_" {
			return nil, x.Tok
		}
		tok := token.ASSIGN
		if info.Defs[id] != nil {
			tok = token.DEFINE
		}
		v, isVar := info.ObjectOf(id).(*types.Var)
		if !isVar || !u.around(v) || u.states[v].state != nil {
			u.fail(e.Pos(), "a type assertion that sets a shared variable")
		}
		return v, tok
	}
	value, tok := target(x.Lhs[0])
	var out []ast.Stmt
	switch {
	case value == nil:
	case yes:
		if u.passed(pointer) != nil {
			u.fail(x.Pos(), "a pointer to a part of a struct kept in "+value.Name())
		}
		if have := u.revealed[value]; tok == token.ASSIGN && (types.IsInterface(value.Type()) && have == nil || have != nil && !types.Identical(have, t)) {
			u.fail(x.Pos(), value.Name()+" gets a value of another type than before")
		}
		if types.IsInterface(value.Type()) {
			u.reveal(value, t)
		}
		out = append(out, u.assignTo(value, u.expr(pointer), tok, x.Pos()))
	case tok == token.DEFINE:
		// Go sets the variable to nil. The copy has no such variable, so ident
		// refuses every use of it that is not left out.
		if u.missing == nil {
			u.missing = map[types.Object]bool{}
		}
		u.missing[value] = true
	default:
		u.fail(x.Pos(), "a type assertion that fails and sets a variable from before")
	}
	if found, tok := target(x.Lhs[1]); found != nil {
		if tok == token.DEFINE && u.uses.assigned[found] == 1 && !u.uses.shared[found] {
			if u.settled == nil {
				u.settled = map[types.Object]bool{}
			}
			u.settled[found] = yes
		}
		out = append(out, u.assignTo(found, u.boolean(yes, x.Rhs[0]), tok, x.Pos()))
	}
	if len(out) == 0 {
		out = append(out, &ast.EmptyStmt{Semicolon: x.Pos(), Implicit: true})
	}
	return out, true
}

// revealSwitch copies the case of a type switch that Go takes.
func (u *copyUnit) revealSwitch(x *ast.TypeSwitchStmt) ([]ast.Stmt, bool) {
	info := u.src.info
	var a *ast.TypeAssertExpr
	named := false
	switch s := x.Assign.(type) {
	case *ast.ExprStmt:
		a, _ = ast.Unparen(s.X).(*ast.TypeAssertExpr)
	case *ast.AssignStmt:
		a, _ = ast.Unparen(s.Rhs[0]).(*ast.TypeAssertExpr)
		named = true
	}
	if a == nil || x.Init != nil || !hidesPointer(info.TypeOf(a.X)) {
		return nil, false
	}
	t := u.behind(a.X)
	if t == nil {
		return nil, false
	}
	pointer := u.pointerIn(a.X)
	if _, plain := pointer.(*ast.Ident); !plain || leavesSwitch(x.Body) {
		u.fail(x.Pos(), "a type switch on an expression, or with a break")
	}
	var chosen *ast.CaseClause
	for _, s := range x.Body.List {
		c := s.(*ast.CaseClause)
		if c.List == nil && chosen == nil {
			chosen = c
		}
		if slices.ContainsFunc(c.List, func(e ast.Expr) bool {
			return !info.Types[e].IsNil() && asserts(t, u.typ(info.TypeOf(e), e.Pos()))
		}) {
			chosen = c
			break
		}
	}
	block := &ast.BlockStmt{Lbrace: x.Pos(), Rbrace: x.End()}
	if chosen == nil {
		return []ast.Stmt{block}, true
	}
	if o, ok := info.Implicits[chosen].(*types.Var); ok && named && mentions(info, chosen, o) {
		if u.passed(pointer) != nil {
			u.fail(x.Pos(), "a pointer to a part of a struct kept in "+o.Name())
		}
		if types.IsInterface(o.Type()) {
			u.reveal(o, t)
		}
		block.List = append(block.List, u.assignTo(o, u.expr(pointer), token.DEFINE, x.Pos()))
	}
	block.List = append(block.List, u.block(chosen.Body)...)
	return []ast.Stmt{block}, true
}

func mentions(info *types.Info, in ast.Node, o types.Object) bool {
	found := false
	ast.Inspect(in, func(n ast.Node) bool {
		id, ok := n.(*ast.Ident)
		found = found || ok && info.Uses[id] == o
		return !found
	})
	return found
}

// leavesSwitch finds a break for the switch with this body.
func leavesSwitch(body *ast.BlockStmt) bool {
	found := false
	ast.Inspect(body, func(n ast.Node) bool {
		switch x := n.(type) {
		case *ast.FuncLit, *ast.ForStmt, *ast.RangeStmt, *ast.SwitchStmt, *ast.TypeSwitchStmt, *ast.SelectStmt:
			return false
		case *ast.BranchStmt:
			found = found || x.Tok == token.BREAK && x.Label == nil
		}
		return true
	})
	return found
}

// knownTruth evaluates a condition about the types behind interfaces.
func (u *copyUnit) knownTruth(e ast.Expr) (value, ok bool) {
	info := u.src.info
	switch x := ast.Unparen(e).(type) {
	case *ast.Ident:
		if value, ok = u.settled[info.Uses[x]]; ok {
			return value, true
		}
	case *ast.BinaryExpr:
		if x.Op != token.EQL && x.Op != token.NEQ {
			return false, false
		}
		for _, pair := range [][2]ast.Expr{{x.X, x.Y}, {x.Y, x.X}} {
			if id, ok := ast.Unparen(pair[0]).(*ast.Ident); ok && info.Types[pair[1]].IsNil() && u.revealed[info.Uses[id]] != nil {
				return x.Op == token.NEQ, true
			}
		}
	}
	return false, false
}

// revealedAssert is x.(T) for an interface with a known pointer, or nil.
func (u *copyUnit) revealedAssert(x *ast.TypeAssertExpr) ast.Expr {
	if x.Type == nil || !hidesPointer(u.src.info.TypeOf(x.X)) {
		return nil
	}
	t := u.behind(x.X)
	if t == nil {
		return nil
	}
	if !asserts(t, u.typ(u.src.info.TypeOf(x.Type), x.Pos())) {
		u.fail(x.Pos(), "a type assertion that always panics")
	}
	return u.expr(u.pointerIn(x.X))
}
