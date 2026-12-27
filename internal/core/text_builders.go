package core

import (
	"go/ast"
	"go/constant"
	"go/parser"
	"go/printer"
	"go/token"
	"go/types"
	"slices"
	"strings"
)

// A strings.Builder keeps the bytes written so far, and a pointer to itself that
// panics if a copy of it is written to. So a local builder that is only used
// through its methods is a slice of bytes:
//
//	var b strings.Builder    var b []byte
//	b.WriteString(s)         b = append(b, s...)
//	b.WriteByte(c)           b = append(b, c)
//	b.WriteRune(r)           b = utf8.AppendRune(b, r)
//	return b.String()        return string(b)
//
// The right side is what the methods do in the Go source. The copies of
// functions from function_copies.go use it, and nothing after that knows about
// builders. The functions of package strings that use a builder, such as
// ToLower, get copies too.

// builderMethods is the source of the methods that have such a replacement.
// Vergo does not follow a builder if its Go release has another one.
var builderMethods = map[string]string{
	"copyCheck":   `{if b.addr == nil {b.addr = (*Builder)(abi.NoEscape(unsafe.Pointer(b)))} else if b.addr != b {panic("strings: illegal use of non-zero Builder copied by value")}}`,
	"grow":        `{buf := bytealg.MakeNoZero(2*cap(b.buf) + n)[:len(b.buf)]; copy(buf, b.buf); b.buf = buf}`,
	"String":      `{return unsafe.String(unsafe.SliceData(b.buf), len(b.buf))}`,
	"Len":         `{return len(b.buf)}`,
	"Cap":         `{return cap(b.buf)}`,
	"Reset":       `{b.addr = nil; b.buf = nil}`,
	"Grow":        `{b.copyCheck(); if n < 0 {panic("strings.Builder.Grow: negative count")}; if cap(b.buf)-len(b.buf) < n {b.grow(n)}}`,
	"Write":       `{b.copyCheck(); b.buf = append(b.buf, p...); return len(p), nil}`,
	"WriteByte":   `{b.copyCheck(); b.buf = append(b.buf, c); return nil}`,
	"WriteRune":   `{b.copyCheck(); n := len(b.buf); b.buf = utf8.AppendRune(b.buf, r); return len(b.buf) - n, nil}`,
	"WriteString": `{b.copyCheck(); b.buf = append(b.buf, s...); return len(s), nil}`,
}

const negativeGrow = "strings.Builder.Grow: negative count"

var byteSlice = types.NewSlice(types.Typ[types.Uint8])

// textVar is the slice of bytes in a copy for a builder in the source.
type textVar struct {
	// room has a bit for each one in the arguments of Grow. It is nil if the
	// source does not look at the capacity.
	room *types.Var
}

func isBuilder(t types.Type) bool {
	if t == nil {
		return false
	}
	if ptr, ok := types.Unalias(t).(*types.Pointer); ok {
		t = ptr.Elem()
	}
	return types.TypeString(types.Unalias(t), nil) == "strings.Builder"
}

// writesBuilder reports whether f is a method of strings.Builder.
func writesBuilder(f *types.Func) bool {
	recv := f.Signature().Recv()
	return recv != nil && isBuilder(recv.Type())
}

func inStrings(p *types.Package) bool { return p != nil && p.Path() == "strings" }

// copiesTexts reports whether functions of p get copies if they, or the functions
// that they call, write to a builder.
func copiesTexts(p *types.Package) bool {
	return inStrings(p) || p != nil && (p.Path() == "path/filepath" || p.Path() == "time" || p.Path() == addressPackage)
}

// builderCall returns the variable and the method of a call such as
// b.WriteString(s).
func builderCall(info *types.Info, e ast.Expr) (*ast.CallExpr, *ast.Ident, string) {
	call, ok := ast.Unparen(e).(*ast.CallExpr)
	if !ok {
		return nil, nil, ""
	}
	sel, ok := ast.Unparen(call.Fun).(*ast.SelectorExpr)
	if !ok || info.Selections[sel] == nil || info.Selections[sel].Kind() != types.MethodVal {
		return nil, nil, ""
	}
	id, ok := ast.Unparen(sel.X).(*ast.Ident)
	if !ok || !isBuilder(info.TypeOf(id)) {
		return nil, nil, ""
	}
	return call, id, sel.Sel.Name
}

// emptyCapacity splits a comparison of b.Cap() with 0. It says whether b has no
// capacity if the comparison is true.
func emptyCapacity(info *types.Info, x *ast.BinaryExpr) (id *ast.Ident, empty bool) {
	_, id, method := builderCall(info, x.X)
	if zero := info.Types[x.Y].Value; id == nil || method != "Cap" || zero == nil || constant.Sign(zero) != 0 {
		return nil, false
	}
	switch x.Op {
	case token.EQL:
		return id, true
	case token.NEQ, token.GTR:
		return id, false
	}
	return nil, false
}

// textVariables finds the builders in a declaration that a slice can replace,
// and says for each whether the source looks at its capacity.
func (src *packageSource) textVariables(decl *ast.FuncDecl) map[types.Object]bool {
	info := src.info
	out := map[types.Object]bool{}
	declare := func(id *ast.Ident, value ast.Expr) {
		o := info.Defs[id]
		if o == nil || !isBuilder(o.Type()) || value == nil && isPointerType(o.Type()) || value != nil && !emptyBuilder(info, value) {
			return
		}
		out[o] = false
	}
	for _, f := range decl.Type.Params.List {
		for _, id := range f.Names {
			if o := info.Defs[id]; o != nil && isBuilder(o.Type()) && isPointerType(o.Type()) {
				out[o] = false // The caller decides, see textSlot.
			}
		}
	}
	ast.Inspect(decl.Body, func(n ast.Node) bool {
		switch x := n.(type) {
		case *ast.ValueSpec:
			for i, id := range x.Names {
				if len(x.Values) == 0 {
					declare(id, nil)
				} else if len(x.Values) == len(x.Names) {
					declare(id, x.Values[i])
				}
			}
		case *ast.AssignStmt:
			if x.Tok == token.DEFINE && len(x.Lhs) == 1 && len(x.Rhs) == 1 {
				declare(x.Lhs[0].(*ast.Ident), x.Rhs[0])
			}
		}
		return true
	})
	if len(out) == 0 {
		return out
	}
	followed := map[*ast.Ident]bool{}
	ast.Inspect(decl.Body, func(n ast.Node) bool {
		follow := func(e ast.Expr, methods ...string) {
			if _, id, method := builderCall(info, e); id != nil && slices.Contains(methods, method) {
				followed[id] = true
			}
		}
		lend := func(e ast.Expr) {
			for _, id := range builderArguments(info, e) {
				followed[id] = true
			}
		}
		switch x := n.(type) {
		case *ast.ExprStmt:
			follow(x.X, "WriteString", "WriteByte", "WriteRune", "Write", "Grow", "Reset")
			lend(x.X)
		case *ast.AssignStmt:
			if ignoresResults(x) {
				follow(x.Rhs[0], "WriteString", "WriteByte", "WriteRune", "Write")
				lend(x.Rhs[0])
			}
		case *ast.BinaryExpr:
			if id, _ := emptyCapacity(info, x); id != nil {
				followed[id] = true
				if _, ok := out[info.Uses[id]]; ok {
					out[info.Uses[id]] = true
				}
			}
		case ast.Expr:
			follow(x, "String", "Len")
		}
		return true
	})
	uses := src.variableUses(decl)
	ast.Inspect(decl.Body, func(n ast.Node) bool {
		if id, ok := n.(*ast.Ident); ok {
			if o := info.Uses[id]; o != nil && (!followed[id] || uses.captured[o]) {
				delete(out, o)
			}
		}
		return true
	})
	return out
}

// ignoresResults is true for _, _ = b.WriteString(s).
func ignoresResults(x *ast.AssignStmt) bool {
	return x.Tok == token.ASSIGN && len(x.Rhs) == 1 && !slices.ContainsFunc(x.Lhs, func(e ast.Expr) bool {
		id, ok := e.(*ast.Ident)
		return !ok || id.Name != "_"
	})
}

// emptyBuilder is true for strings.Builder{}, &strings.Builder{} and
// new(strings.Builder).
func emptyBuilder(info *types.Info, e ast.Expr) bool {
	e = ast.Unparen(e)
	if x, ok := partAddress(e); ok {
		e = ast.Unparen(x)
	}
	switch x := e.(type) {
	case *ast.CompositeLit:
		return len(x.Elts) == 0
	case *ast.CallExpr:
		id, ok := ast.Unparen(x.Fun).(*ast.Ident)
		if !ok {
			return false
		}
		b, ok := info.Uses[id].(*types.Builtin)
		return ok && b.Name() == "new"
	}
	return false
}

// knowsBuilder reports whether the methods of strings.Builder are the known ones.
func (t *sourceTable) knowsBuilder() bool {
	if t.builder != nil {
		return *t.builder
	}
	known := false
	for p := range t.packages {
		if inStrings(p) {
			known = t.sameBuilder(p)
		}
	}
	t.builder = &known
	return known
}

func (t *sourceTable) sameBuilder(p *types.Package) bool {
	name, ok := p.Scope().Lookup("Builder").(*types.TypeName)
	if !ok {
		return false
	}
	named, ok := name.Type().(*types.Named)
	if !ok || named.NumMethods() != len(builderMethods) {
		return false
	}
	for m := range named.Methods() {
		_, decl := t.declaration(m)
		if decl == nil || sourceKey(decl.Body) != builderKey(builderMethods[m.Name()]) {
			return false
		}
	}
	return true
}

// sourceKey prints a body on one line, without its comments and spaces.
func sourceKey(body *ast.BlockStmt) string {
	var out strings.Builder
	if err := printer.Fprint(&out, token.NewFileSet(), body); err != nil {
		return ""
	}
	return builderKey(out.String())
}

func builderKey(s string) string {
	return strings.NewReplacer(" ", "", "\t", "", "\n", "", ";", "").Replace(s)
}

// findTexts declares the slices for the builders in the source of this copy.
func (u *copyUnit) findTexts() {
	u.texts = map[types.Object]*textVar{}
	if !u.c.table.knowsBuilder() {
		return
	}
	for o, capacity := range u.src.textVariables(u.decl) {
		if !within(u.node, o.Pos()) || !within(u.decl.Body, o.Pos()) {
			continue
		}
		text := &textVar{}
		if capacity {
			text.room = types.NewVar(o.Pos(), u.pkg.pkg, o.Name()+"Room", types.Typ[types.Int])
			u.owned[text.room] = true
		}
		u.texts[o] = text
	}
}

// appendRune returns utf8.AppendRune.
func (t *sourceTable) appendRune(from types.Object) *types.Func {
	for _, p := range from.Pkg().Imports() {
		if p.Path() == "unicode/utf8" {
			f, _ := p.Scope().Lookup("AppendRune").(*types.Func)
			return f
		}
	}
	return nil
}

// textStmt copies a statement that declares or changes a builder.
func (u *copyUnit) textStmt(s ast.Stmt) ([]ast.Stmt, bool) {
	if len(u.texts) == 0 {
		return nil, false
	}
	info := u.src.info
	switch x := s.(type) {
	case *ast.ExprStmt:
		if out, ok := u.writeCall(x.X); ok {
			return out, true
		}
		return u.write(x.X)
	case *ast.AssignStmt:
		if ignoresResults(x) {
			if out, ok := u.writeCall(x.Rhs[0]); ok {
				return out, true
			}
			return u.write(x.Rhs[0])
		}
		if x.Tok != token.DEFINE || len(x.Lhs) != 1 {
			return nil, false
		}
		id := x.Lhs[0].(*ast.Ident)
		if u.texts[info.Defs[id]] == nil {
			return nil, false
		}
		return u.declareTexts([]*ast.Ident{id}, x.Pos()), true
	case *ast.DeclStmt:
		decl := x.Decl.(*ast.GenDecl)
		var out []ast.Stmt
		found := false
		for _, spec := range decl.Specs {
			if v, ok := spec.(*ast.ValueSpec); ok {
				var texts []*ast.Ident
				for _, id := range v.Names {
					if u.texts[info.Defs[id]] != nil {
						texts = append(texts, id)
					}
				}
				if len(texts) != 0 {
					found = true
					if len(texts) != len(v.Names) {
						u.fail(x.Pos(), "a strings.Builder declared beside another variable")
					}
					out = append(out, u.declareTexts(texts, x.Pos())...)
					continue
				}
			}
			one := *decl
			one.Specs = []ast.Spec{spec}
			out = append(out, u.generic(&ast.DeclStmt{Decl: &one}).(ast.Stmt))
		}
		return out, found
	}
	return nil, false
}

func (u *copyUnit) declareTexts(ids []*ast.Ident, pos token.Pos) []ast.Stmt {
	var out []ast.Stmt
	declare := func(v *types.Var) {
		spec := &ast.ValueSpec{Names: []*ast.Ident{u.c.definition(v)}, Type: &ast.Ident{NamePos: pos, Name: "_"}}
		out = append(out, &ast.DeclStmt{Decl: &ast.GenDecl{TokPos: pos, Tok: token.VAR, Specs: []ast.Spec{spec}}})
	}
	for _, id := range ids {
		o := u.src.info.Defs[id].(*types.Var)
		declare(u.variable(o))
		if room := u.texts[o].room; room != nil {
			declare(room)
		}
	}
	return out
}

// write copies a call that changes a builder.
func (u *copyUnit) write(e ast.Expr) ([]ast.Stmt, bool) {
	call, id, method := builderCall(u.src.info, e)
	if call == nil || u.texts[u.src.info.Uses[id]] == nil {
		return nil, false
	}
	pos := call.Pos()
	o := u.src.info.Uses[id].(*types.Var)
	room := u.texts[o].room
	bytes := func() ast.Expr { return u.c.use(u.variable(o), id.Pos()) }
	set := func(to ast.Expr, value ast.Expr) ast.Stmt {
		return &ast.AssignStmt{Lhs: []ast.Expr{to}, TokPos: pos, Tok: token.ASSIGN, Rhs: []ast.Expr{value}}
	}
	number := func(n int64) ast.Expr { return u.c.constant(constant.MakeInt64(n), types.Typ[types.Int], pos) }
	switch method {
	case "Reset":
		none := u.c.use(types.Universe.Lookup("nil"), pos)
		u.c.info.Types[none] = u.c.template("b == nil").operand
		out := []ast.Stmt{set(bytes(), none)}
		if room != nil {
			out = append(out, set(u.c.use(room, pos), number(0)))
		}
		return out, true
	case "Grow":
		n := call.Args[0]
		if room == nil && u.neverNegative(n) {
			return []ast.Stmt{&ast.EmptyStmt{Semicolon: pos, Implicit: true}}, true
		}
		v := types.NewVar(pos, u.pkg.pkg, "n", types.Typ[types.Int])
		u.owned[v] = true
		message := u.c.constant(constant.MakeString(negativeGrow), types.Typ[types.String], pos)
		check := &ast.IfStmt{
			If:   pos,
			Init: &ast.AssignStmt{Lhs: []ast.Expr{u.c.definition(v)}, TokPos: pos, Tok: token.DEFINE, Rhs: []ast.Expr{u.expr(n)}},
			Cond: u.c.binary(u.c.use(v, pos), token.LSS, number(0), types.Typ[types.Bool], pos),
			Body: &ast.BlockStmt{Lbrace: pos, List: []ast.Stmt{&ast.ExprStmt{X: u.c.builtin(`panic("")`, pos, message)}}, Rbrace: pos},
		}
		if room != nil {
			more := u.c.binary(u.c.use(room, pos), token.OR, u.c.use(v, pos), types.Typ[types.Int], pos)
			check.Else = &ast.BlockStmt{Lbrace: pos, List: []ast.Stmt{set(u.c.use(room, pos), more)}, Rbrace: pos}
		}
		return []ast.Stmt{check}, true
	}
	value := u.expr(call.Args[0])
	switch method {
	case "WriteString":
		add := u.c.builtin("append(b, s...)", pos, bytes(), value)
		add.Ellipsis = pos
		return []ast.Stmt{set(bytes(), add)}, true
	case "Write":
		add := u.c.builtin("append(b, b...)", pos, bytes(), value)
		add.Ellipsis = pos
		return []ast.Stmt{set(bytes(), add)}, true
	case "WriteByte":
		return []ast.Stmt{set(bytes(), u.c.builtin("append(b, c)", pos, bytes(), value))}, true
	case "WriteRune":
		builder, _ := types.Unalias(derefType(o.Type())).(*types.Named)
		f := u.c.table.appendRune(builder.Obj())
		if f == nil {
			u.fail(pos, "a WriteRune without package utf8")
		}
		add := &ast.CallExpr{Fun: u.c.use(f, pos), Lparen: pos, Args: []ast.Expr{bytes(), value}, Rparen: pos}
		u.c.info.Types[add] = types.TypeAndValue{Type: byteSlice}
		return []ast.Stmt{set(bytes(), add)}, true
	}
	u.fail(pos, "strings.Builder."+method+" in this place")
	return nil, false
}

// neverNegative is true for a constant and for len(x).
func (u *copyUnit) neverNegative(e ast.Expr) bool {
	if v := u.src.info.Types[e].Value; v != nil {
		return constant.Sign(v) >= 0
	}
	call, ok := ast.Unparen(e).(*ast.CallExpr)
	if !ok {
		return false
	}
	id, ok := ast.Unparen(call.Fun).(*ast.Ident)
	if !ok || len(call.Args) != 1 {
		return false
	}
	if _, plain := ast.Unparen(call.Args[0]).(*ast.Ident); !plain {
		return false // It could panic.
	}
	b, ok := u.src.info.Uses[id].(*types.Builtin)
	return ok && b.Name() == "len"
}

// textExpr copies an expression that reads a builder, or returns nil.
func (u *copyUnit) textExpr(e ast.Expr) ast.Expr {
	if len(u.texts) == 0 {
		return nil
	}
	info := u.src.info
	if x, ok := e.(*ast.BinaryExpr); ok {
		id, empty := emptyCapacity(info, x)
		if id == nil || u.texts[info.Uses[id]] == nil {
			return nil
		}
		return u.noCapacity(info.Uses[id].(*types.Var), empty, x.Pos())
	}
	call, id, method := builderCall(info, e)
	if call == nil || u.texts[info.Uses[id]] == nil {
		return nil
	}
	bytes := u.c.use(u.variable(info.Uses[id].(*types.Var)), id.Pos())
	switch method {
	case "String":
		return u.c.builtin("string(b)", e.Pos(), bytes)
	case "Len":
		return u.c.builtin("len(b)", e.Pos(), bytes)
	}
	return nil
}

// noCapacity is room|len(b) == 0, or the opposite. A builder has no capacity
// until Grow makes some or it holds a byte.
func (u *copyUnit) noCapacity(o *types.Var, empty bool, pos token.Pos) ast.Expr {
	op := token.NEQ
	if empty {
		op = token.EQL
	}
	held := u.c.builtin("len(b)", pos, u.c.use(u.variable(o), pos))
	all := u.c.binary(u.c.use(u.texts[o].room, pos), token.OR, held, types.Typ[types.Int], pos)
	return u.c.binary(all, op, u.c.constant(constant.MakeInt64(0), types.Typ[types.Int], pos), types.Typ[types.Bool], pos)
}

func (c *copier) binary(x ast.Expr, op token.Token, y ast.Expr, t types.Type, pos token.Pos) ast.Expr {
	e := &ast.BinaryExpr{X: x, OpPos: pos, Op: op, Y: y}
	c.info.Types[e] = types.TypeAndValue{Type: t}
	return e
}

// builtin calls the function of a template with other arguments.
func (c *copier) builtin(template string, pos token.Pos, args ...ast.Expr) *ast.CallExpr {
	t := c.template(template)
	fun := &ast.Ident{NamePos: pos, Name: t.name}
	c.info.Types[fun] = t.fun
	c.info.Uses[fun] = types.Universe.Lookup(t.name)
	out := &ast.CallExpr{Fun: fun, Lparen: pos, Args: args, Rparen: pos}
	c.info.Types[out] = types.TypeAndValue{Type: t.result}
	return out
}

// textTemplate has what the type checker says about an expression with a slice of
// bytes b, a string s, a byte c and a slice of characters r. Only the type checker can say that something
// is a type or a predeclared function.
type textTemplate struct {
	name    string
	fun     types.TypeAndValue
	operand types.TypeAndValue // the right side
	result  types.Type
}

func (c *copier) template(source string) *textTemplate {
	if t := c.templates[source]; t != nil {
		return t
	}
	pkg := types.NewPackage("text", "text")
	for name, t := range map[string]types.Type{"b": byteSlice, "s": types.Typ[types.String], "c": types.Typ[types.Uint8], "r": runeSlice} {
		pkg.Scope().Insert(types.NewVar(token.NoPos, pkg, name, t))
	}
	e, info, err := checkExpression(pkg, source)
	if err != nil {
		panic(err) // The sources are constants in this file.
	}
	t := &textTemplate{}
	switch x := e.(type) {
	case *ast.CallExpr:
		t.name, t.fun, t.result = x.Fun.(*ast.Ident).Name, info.Types[x.Fun], info.TypeOf(x)
	case *ast.BinaryExpr:
		t.operand = info.Types[x.Y]
	}
	if c.templates == nil {
		c.templates = map[string]*textTemplate{}
	}
	c.templates[source] = t
	return t
}

func checkExpression(pkg *types.Package, source string) (ast.Expr, *types.Info, error) {
	e, err := parser.ParseExpr(source)
	if err != nil {
		return nil, nil, err
	}
	info := &types.Info{Types: map[ast.Expr]types.TypeAndValue{}}
	return e, info, types.CheckExpr(token.NewFileSet(), pkg, token.NoPos, e, info)
}
