package core

import (
	"go/ast"
	"go/token"
	"go/types"
	"slices"
)

// A function can write to a builder of its caller:
//
//	func add(b *strings.Builder, s string) { b.WriteString(s) }
//
// The copy gets the bytes so far and returns the new ones, so add(&b, s) becomes
// b = add(b, s).
//
// fmt.Fprintf(&b, "%d", n) writes the text that fmt.Sprintf("%d", n) returns.

// printers is the source of the two functions, which shows that.
var printers = map[string]string{
	"Fprintf": `{p := newPrinter(); p.doPrintf(format, a); n, err = w.Write(p.buf); p.free(); return}`,
	"Sprintf": `{p := newPrinter(); p.doPrintf(format, a); s := string(p.buf); p.free(); return s}`,
}

// builderArgument returns the variable whose builder the argument e points to.
func builderArgument(info *types.Info, e ast.Expr) *ast.Ident {
	if x, ok := partAddress(e); ok {
		if id, ok := ast.Unparen(x).(*ast.Ident); ok && isBuilder(info.TypeOf(id)) && !isPointerType(info.TypeOf(id)) {
			return id
		}
		return nil
	}
	if id, ok := ast.Unparen(e).(*ast.Ident); ok && isBuilder(info.TypeOf(id)) && isPointerType(info.TypeOf(id)) {
		return id
	}
	return nil
}

// builderArguments lists the builders that a call can write to.
func builderArguments(info *types.Info, e ast.Expr) []*ast.Ident {
	call, ok := ast.Unparen(e).(*ast.CallExpr)
	if !ok || staticFunction(info, callee(call)) == nil {
		return nil
	}
	var out []*ast.Ident
	for _, a := range call.Args {
		if id := builderArgument(info, a); id != nil {
			out = append(out, id)
		}
	}
	return out
}

// text is the variable for the builder that e points to in this copy, or nil.
func (u *copyUnit) text(e ast.Expr) *types.Var {
	if id := builderArgument(u.src.info, e); id != nil {
		if o, ok := u.src.info.Uses[id].(*types.Var); ok && u.texts[o] != nil {
			return u.variable(o)
		}
	}
	return nil
}

// writeCall copies a call without results that writes to builders.
func (u *copyUnit) writeCall(e ast.Expr) ([]ast.Stmt, bool) {
	call, ok := ast.Unparen(e).(*ast.CallExpr)
	if !ok {
		return nil, false
	}
	var texts []*types.Var
	for _, a := range call.Args {
		if v := u.text(a); v != nil {
			if slices.Contains(texts, v) {
				u.fail(a.Pos(), "one strings.Builder for two arguments")
			}
			texts = append(texts, v)
		}
	}
	if len(texts) == 0 {
		return nil, false
	}
	pos := call.Pos()
	f := staticFunction(u.src.info, callee(call))
	if f != nil && f.FullName() == "fmt.Fprintf" {
		if len(texts) != 1 || u.text(call.Args[0]) == nil {
			u.fail(pos, "a strings.Builder as an argument of a format")
		}
		return []ast.Stmt{u.printTo(f, call, texts[0])}, true
	}
	v := u.value(call.Fun, false)
	if v == nil || v.code == nil || v.code.sig.Results().Len() != 0 {
		u.fail(pos, "a strings.Builder passed to a function with results, or to one that is not known")
	}
	cp, args := u.copyFor(v, call, false)
	cp.emit()
	out := &ast.CallExpr{Fun: u.c.use(cp.fn, pos), Lparen: call.Lparen, Args: args, Rparen: call.Rparen}
	if cp.fn.Signature().Variadic() {
		out.Ellipsis = call.Ellipsis
	}
	u.c.info.Types[out] = types.TypeAndValue{Type: byteSlice}
	if len(texts) > 1 {
		u.c.info.Types[out] = types.TypeAndValue{Type: cp.fn.Signature().Results()}
	}
	var to []ast.Expr
	for _, v := range texts {
		to = append(to, u.c.use(v, pos))
	}
	return []ast.Stmt{&ast.AssignStmt{Lhs: to, TokPos: pos, Tok: token.ASSIGN, Rhs: []ast.Expr{out}}}, true
}

// printTo appends what Sprintf returns for the arguments of a call of Fprintf.
func (u *copyUnit) printTo(f *types.Func, call *ast.CallExpr, text *types.Var) ast.Stmt {
	pos := call.Pos()
	sprintf, _ := f.Pkg().Scope().Lookup("Sprintf").(*types.Func)
	for _, g := range []*types.Func{f, sprintf} {
		if _, decl := u.c.table.declaration(g); decl == nil || sourceKey(decl.Body) != builderKey(printers[g.Name()]) {
			u.fail(pos, "fmt.Fprintf of this Go release")
		}
	}
	var args []ast.Expr
	for _, a := range call.Args[1:] {
		args = append(args, u.expr(a))
	}
	made := &ast.CallExpr{Fun: u.c.use(sprintf, pos), Lparen: call.Lparen, Args: args, Ellipsis: call.Ellipsis, Rparen: call.Rparen}
	u.c.info.Types[made] = types.TypeAndValue{Type: types.Typ[types.String]}
	add := u.c.builtin("append(b, s...)", pos, u.c.use(text, pos), made)
	add.Ellipsis = pos
	return &ast.AssignStmt{Lhs: []ast.Expr{u.c.use(text, pos)}, TokPos: pos, Tok: token.ASSIGN, Rhs: []ast.Expr{add}}
}

// textSlot is the parameter for the bytes of a builder.
func (u *copyUnit) textSlot(v *types.Var, from types.Object, code *functionCode, pos token.Pos) slot {
	if from != nil {
		if _, ok := code.src.textVariables(code.decl)[from]; !ok || code.lit != nil {
			u.fail(pos, "a strings.Builder passed to "+code.name+", which does more than write to it")
		}
	}
	name := "_"
	if from != nil {
		name = from.Name()
	}
	return slot{typ: byteSlice, name: name, expr: func() ast.Expr { return u.c.use(v, pos) }, set: func(n *copyUnit, p *types.Var) {
		if from == nil {
			u.fail(pos, "a strings.Builder that the called function has no name for")
		}
		n.define(from, p)
		n.texts[from] = &textVar{}
		n.gives = append(n.gives, p)
	}}
}

// giveTexts returns the builders of the caller.
func (u *copyUnit) giveTexts(pos token.Pos) ast.Stmt {
	out := &ast.ReturnStmt{Return: pos}
	for _, v := range u.gives {
		out.Results = append(out.Results, u.c.use(v, pos))
	}
	return out
}
