package core

import (
	"crypto/sha256"
	_ "embed"
	"go/ast"
	"go/constant"
	"go/token"
	"go/types"
	"strings"

	"golang.org/x/tools/go/ssa"
)

// A SHA-256 checksum is a function of the bytes that it is for, about which a
// proof knows nothing else, see Digest.lean. The copies of functions from
// function_copies.go keep the bytes that a hash got in a slice, as they do for a
// strings.Builder:
//
//	h := sha256.New()        var h []byte
//	h.Write(p)               h = append(h, p...)
//	io.WriteString(h, s)     h = append(h, s...)
//	fmt.Fprintf(h, f, x)     h = append(h, fmt.Sprintf(f, x)...)
//	h.Sum(b)                 append(b, bytes(checksum(string(h)))...)
//	h.Sum(sum[:0])           sum = checksum(string(h))
//	sha256.Sum256(p)         checksum(string(p))
//
// The functions checksum and bytes have no body. Bytes returns the bytes of an
// array, and also replaces sum[:] where a call only reads it.

const (
	digestOp    = "sha256"
	arrayBytes  = "array-bytes"
	digestStand = "model·sha256·"
	arrayStand  = "model·bytes·"
	digestArray = "[32]uint8"

	// DigestText is what Vergo assumes about checksums.
	DigestText = "the SHA-256 checksums of package crypto/sha256 depend only on the bytes that they are for. A proof uses nothing else about them, also not that different bytes have different checksums."
)

//go:embed Digest.lean
var digestSupport string

func isDigestFunction(info *types.Info, c *ast.CallExpr, name string) bool {
	s, ok := ast.Unparen(c.Fun).(*ast.SelectorExpr)
	if !ok {
		return false
	}
	f, ok := info.Uses[s.Sel].(*types.Func)
	return ok && f.Pkg() != nil && f.Pkg().Path() == "crypto/sha256" && f.Name() == name
}

// asksDigest reports whether n is a call that makes a checksum.
func asksDigest(info *types.Info, n ast.Node) bool {
	c, ok := n.(*ast.CallExpr)
	return ok && (isDigestFunction(info, c, "New") || isDigestFunction(info, c, "Sum256"))
}

// byteArray returns the length of an array of bytes.
func byteArray(t types.Type) (int64, bool) {
	if t == nil {
		return 0, false
	}
	a, ok := t.Underlying().(*types.Array)
	if !ok || !types.Identical(a.Elem(), types.Typ[types.Uint8]) {
		return 0, false
	}
	return a.Len(), true
}

// digestState is the part of a copyUnit for checksums.
type digestState struct {
	hashes map[types.Object]bool       // the variables with a hash
	reads  map[*ast.SliceExpr]ast.Expr // sum[:] where only its bytes matter
	sums   map[*ast.CallExpr]ast.Expr  // the array sum of a call h.Sum(sum[:0])
}

// hashCall splits the call h.name(args) if h is a hash of this copy.
func (u *copyUnit) hashCall(e ast.Expr) (*ast.CallExpr, *ast.Ident, string) {
	return hashCall(u.src.info, u.hashes, e)
}

func hashCall(info *types.Info, hashes map[types.Object]bool, e ast.Expr) (*ast.CallExpr, *ast.Ident, string) {
	c, ok := ast.Unparen(e).(*ast.CallExpr)
	if !ok {
		return nil, nil, ""
	}
	s, ok := ast.Unparen(c.Fun).(*ast.SelectorExpr)
	if !ok {
		return nil, nil, ""
	}
	id, ok := ast.Unparen(s.X).(*ast.Ident)
	if !ok || !hashes[info.Uses[id]] {
		return nil, nil, ""
	}
	return c, id, s.Sel.Name
}

// hashWriter returns the hash that a call of io.WriteString or fmt.Fprintf
// writes to, and the name of that function.
func hashWriter(info *types.Info, hashes map[types.Object]bool, e ast.Expr) (*ast.CallExpr, *ast.Ident, string) {
	c, ok := ast.Unparen(e).(*ast.CallExpr)
	if !ok || len(c.Args) == 0 {
		return nil, nil, ""
	}
	id, ok := ast.Unparen(c.Args[0]).(*ast.Ident)
	if !ok || !hashes[info.Uses[id]] {
		return nil, nil, ""
	}
	s, ok := ast.Unparen(c.Fun).(*ast.SelectorExpr)
	if !ok {
		return nil, nil, ""
	}
	f, ok := info.Uses[s.Sel].(*types.Func)
	if !ok || f.Pkg() == nil {
		return nil, nil, ""
	}
	switch name := f.Pkg().Path() + "." + f.Name(); name {
	case "io.WriteString", "fmt.Fprintf":
		return c, id, name
	}
	return nil, nil, ""
}

// readsArguments reports whether the call c only reads the bytes that its
// arguments lead to, and keeps none of them.
func readsArguments(info *types.Info, c *ast.CallExpr, i int) bool {
	if info.Types[c.Fun].IsType() {
		b, ok := info.TypeOf(c.Fun).Underlying().(*types.Basic)
		return ok && b.Info()&types.IsString != 0
	}
	switch f := ast.Unparen(c.Fun).(type) {
	case *ast.Ident:
		b, ok := info.Uses[f].(*types.Builtin)
		return ok && i == 1 && (b.Name() == "append" && c.Ellipsis.IsValid() || b.Name() == "copy")
	case *ast.SelectorExpr:
		o, ok := info.Uses[f.Sel].(*types.Func)
		if !ok || o.Pkg() == nil {
			return false
		}
		switch o.Pkg().Path() + "." + o.Name() {
		case "bytes.Equal", "bytes.Compare", "encoding/hex.EncodeToString", "encoding/base64.EncodeToString", "crypto/sha256.Sum256", "fmt.Sprintf":
			return true
		}
	}
	return false
}

// findDigests finds the hashes of this copy, and the slices of arrays that only
// lend their bytes. It leaves out every variable with another use.
func (u *copyUnit) findDigests() {
	u.hashes, u.reads, u.sums = map[types.Object]bool{}, map[*ast.SliceExpr]ast.Expr{}, map[*ast.CallExpr]ast.Expr{}
	info, body := u.src.info, u.decl.Body
	uses := u.src.variableUses(u.decl)
	ast.Inspect(body, func(n ast.Node) bool {
		if x, ok := n.(*ast.AssignStmt); ok && x.Tok == token.DEFINE && len(x.Lhs) == 1 && len(x.Rhs) == 1 {
			c, ok := ast.Unparen(x.Rhs[0]).(*ast.CallExpr)
			if o := info.Defs[x.Lhs[0].(*ast.Ident)]; ok && o != nil && isDigestFunction(info, c, "New") && within(u.node, o.Pos()) {
				u.hashes[o] = true
			}
		}
		return true
	})
	followed := map[*ast.Ident]bool{}
	arrays := map[types.Object][]*ast.SliceExpr{} // those that only lend their bytes
	array := func(e ast.Expr) (*ast.SliceExpr, *types.Var) {
		x, ok := ast.Unparen(e).(*ast.SliceExpr)
		if !ok || x.Slice3 {
			return nil, nil
		}
		id, ok := ast.Unparen(x.X).(*ast.Ident)
		if !ok {
			return nil, nil
		}
		o, ok := info.Uses[id].(*types.Var)
		if _, bytes := byteArray(info.TypeOf(id)); !ok || !bytes || !within(u.decl, o.Pos()) {
			return nil, nil
		}
		return x, o
	}
	lend := func(e ast.Expr) {
		if x, o := array(e); x != nil {
			arrays[o] = append(arrays[o], x)
		}
	}
	statement := func(e ast.Expr) {
		c, id, name := hashCall(info, u.hashes, e)
		if c == nil {
			if _, id, _ := hashWriter(info, u.hashes, e); id != nil {
				followed[id] = true
			}
			return
		}
		switch name {
		case "Write", "Reset":
			followed[id] = true
		case "Sum":
			x, o := array(c.Args[0])
			if x == nil || x.Low != nil || x.High == nil {
				return
			}
			zero := info.Types[x.High].Value
			if size, _ := byteArray(o.Type()); size == sha256.Size && zero != nil && constant.Sign(zero) == 0 {
				followed[id] = true
				arrays[o] = append(arrays[o], x)
				u.sums[c] = x.X
			}
		}
	}
	ast.Inspect(body, func(n ast.Node) bool {
		switch x := n.(type) {
		case *ast.ExprStmt:
			statement(x.X)
		case *ast.AssignStmt:
			if ignoresResults(x) {
				statement(x.Rhs[0])
			}
		case *ast.ReturnStmt:
			for _, e := range x.Results {
				lend(e)
			}
		case *ast.CallExpr:
			for i, a := range x.Args {
				if readsArguments(info, x, i) {
					lend(a)
				}
			}
			c, id, name := hashCall(info, u.hashes, x)
			if c != nil && (name == "Sum" && u.sums[c] == nil || name == "Size" || name == "BlockSize") {
				followed[id] = true
			}
			if c != nil && name == "Write" {
				lend(c.Args[0])
			}
		}
		return true
	})
	ast.Inspect(body, func(n ast.Node) bool {
		if id, ok := n.(*ast.Ident); ok {
			if o := info.Uses[id]; o != nil && (!followed[id] || uses.captured[o]) {
				delete(u.hashes, o)
			}
		}
		return true
	})
	// An address or another slice of an array could change it while a call reads it.
	all := map[types.Object]int{}
	ast.Inspect(u.decl, func(n ast.Node) bool {
		switch x := n.(type) {
		case *ast.UnaryExpr:
			if id := storedVariable(info, x.X); x.Op == token.AND && id != nil {
				all[info.ObjectOf(id)]++
			}
		case *ast.SliceExpr:
			if id := storedVariable(info, x.X); id != nil {
				all[info.ObjectOf(id)]++
			}
		case *ast.SelectorExpr:
			if sel := info.Selections[x]; sel != nil && sel.Kind() == types.MethodVal {
				if recv := sel.Obj().(*types.Func).Signature().Recv(); recv != nil && isPointerType(recv.Type()) {
					if id := storedVariable(info, x.X); id != nil && !isPointerType(info.TypeOf(x.X)) {
						all[info.ObjectOf(id)]++
					}
				}
			}
		}
		return true
	})
	for o, list := range arrays {
		if all[o] != len(list) || uses.captured[o] {
			continue
		}
		for _, x := range list {
			u.reads[x] = x.X
		}
	}
	for c := range u.sums {
		s := ast.Unparen(c.Args[0]).(*ast.SliceExpr)
		if u.reads[s] == nil {
			if _, id, _ := hashCall(info, u.hashes, c); id != nil {
				delete(u.hashes, info.Uses[id])
			}
		}
	}
	for o := range u.hashes {
		if u.texts == nil {
			u.texts = map[types.Object]*textVar{}
		}
		u.texts[o] = &textVar{}
	}
}

// checksum is the checksum of a slice of bytes.
func (u *copyUnit) checksum(bytes ast.Expr, pos token.Pos) ast.Expr {
	array := types.NewArray(types.Typ[types.Uint8], sha256.Size)
	return u.bodyless(digestStand, []types.Type{types.Typ[types.String]}, false, []types.Type{array}, []ast.Expr{u.c.builtin("string(b)", pos, bytes)}, pos)
}

// arrayText has the bytes of an array.
func (u *copyUnit) arrayText(x ast.Expr, t types.Type, pos token.Pos) ast.Expr {
	return u.bodyless(arrayStand, []types.Type{t}, false, []types.Type{types.Typ[types.String]}, []ast.Expr{x}, pos)
}

// digestStmt copies a statement that makes or changes a hash.
func (u *copyUnit) digestStmt(s ast.Stmt) ([]ast.Stmt, bool) {
	if len(u.hashes) == 0 {
		return nil, false
	}
	info := u.src.info
	var e ast.Expr
	switch x := s.(type) {
	case *ast.ExprStmt:
		e = x.X
	case *ast.AssignStmt:
		if x.Tok == token.DEFINE && len(x.Lhs) == 1 {
			if id := x.Lhs[0].(*ast.Ident); u.hashes[info.Defs[id]] {
				return u.declareTexts([]*ast.Ident{id}, x.Pos()), true
			}
		}
		if !ignoresResults(x) {
			return nil, false
		}
		e = x.Rhs[0]
	default:
		return nil, false
	}
	pos := s.Pos()
	set := func(to, value ast.Expr) ([]ast.Stmt, bool) {
		return []ast.Stmt{&ast.AssignStmt{Lhs: []ast.Expr{to}, TokPos: pos, Tok: token.ASSIGN, Rhs: []ast.Expr{value}}}, true
	}
	bytes := func(id *ast.Ident) ast.Expr { return u.c.use(u.variable(info.Uses[id].(*types.Var)), id.Pos()) }
	add := func(id *ast.Ident, value ast.Expr) ([]ast.Stmt, bool) {
		template := "append(b, b...)"
		if b, ok := u.c.info.TypeOf(value).Underlying().(*types.Basic); ok && b.Info()&types.IsString != 0 {
			template = "append(b, s...)"
		}
		more := u.c.builtin(template, pos, bytes(id), value)
		more.Ellipsis = pos
		return set(bytes(id), more)
	}
	if c, id, name := u.hashCall(e); c != nil {
		switch name {
		case "Reset":
			none := u.c.use(types.Universe.Lookup("nil"), pos)
			u.c.info.Types[none] = u.c.template("b == nil").operand
			return set(bytes(id), none)
		case "Write":
			return add(id, u.expr(c.Args[0]))
		case "Sum":
			if to := u.sums[c]; to != nil {
				return set(u.expr(to), u.checksum(bytes(id), pos))
			}
		}
		return nil, false
	}
	c, id, name := hashWriter(info, u.hashes, e)
	if c == nil {
		return nil, false
	}
	if name == "io.WriteString" {
		return add(id, u.expr(c.Args[1]))
	}
	f := info.Uses[ast.Unparen(c.Fun).(*ast.SelectorExpr).Sel].Pkg().Scope().Lookup("Sprintf")
	text := &ast.CallExpr{Fun: u.c.use(f, pos), Lparen: pos, Ellipsis: c.Ellipsis, Rparen: pos}
	for _, a := range c.Args[1:] {
		text.Args = append(text.Args, u.expr(a))
	}
	u.c.info.Types[text] = types.TypeAndValue{Type: types.Typ[types.String]}
	return add(id, text)
}

// digestExpr copies an expression that makes a checksum or reads one, or returns nil.
func (u *copyUnit) digestExpr(e ast.Expr) ast.Expr {
	info, pos := u.src.info, e.Pos()
	switch x := e.(type) {
	case *ast.SliceExpr:
		of := u.reads[x]
		if of == nil {
			return nil
		}
		text := u.arrayText(u.expr(of), u.typ(info.TypeOf(of), pos), pos)
		if x.Low != nil || x.High != nil {
			part := &ast.SliceExpr{X: text, Lbrack: x.Lbrack, Rbrack: x.Rbrack}
			if x.Low != nil {
				part.Low = u.expr(x.Low)
			}
			if x.High != nil {
				part.High = u.expr(x.High)
			}
			u.c.info.Types[part] = types.TypeAndValue{Type: types.Typ[types.String]}
			text = part
		}
		return u.c.bytesOf(text, pos)
	case *ast.CallExpr:
		if isDigestFunction(info, x, "Sum256") {
			return u.checksum(u.expr(x.Args[0]), pos)
		}
		c, id, name := u.hashCall(x)
		if c == nil {
			return nil
		}
		switch name {
		case "Size":
			return u.c.constant(constant.MakeInt64(sha256.Size), types.Typ[types.Int], pos)
		case "BlockSize":
			return u.c.constant(constant.MakeInt64(sha256.BlockSize), types.Typ[types.Int], pos)
		case "Sum":
			sum := u.checksum(u.c.use(u.variable(info.Uses[id].(*types.Var)), pos), pos)
			text := u.arrayText(sum, u.c.info.TypeOf(sum), pos)
			if info.Types[c.Args[0]].IsNil() {
				return u.c.bytesOf(text, pos)
			}
			out := u.c.builtin("append(b, s...)", pos, u.expr(c.Args[0]), text)
			out.Ellipsis = pos
			return out
		}
	}
	return nil
}

// bytesOf is []byte(text).
func (c *copier) bytesOf(text ast.Expr, pos token.Pos) ast.Expr {
	e, info, err := checkExpression(types.NewPackage("text", "text"), `[]byte("")`)
	if err != nil {
		panic(err)
	}
	fun := &ast.ArrayType{Lbrack: pos, Elt: &ast.Ident{NamePos: pos, Name: "byte"}}
	c.info.Types[fun] = info.Types[e.(*ast.CallExpr).Fun]
	out := &ast.CallExpr{Fun: fun, Lparen: pos, Args: []ast.Expr{text}, Rparen: pos}
	c.info.Types[out] = types.TypeAndValue{Type: byteSlice}
	return out
}

// digestCall lowers a call of checksum or bytes.
func (l *lowering) digestCall(env bindings, c *ssa.Call) *Expr {
	op := digestFunction(c.Call.StaticCallee())
	if op == "" || len(c.Call.Args) != 1 {
		return nil
	}
	x, t := l.value(env, c.Call.Args[0]), l.typ(c.Type())
	if x == nil || op == digestOp && x.Type != "string" {
		return nil
	}
	if op == digestOp {
		l.p.Erased |= erasedDigest
	}
	return &Expr{Op: op, Type: t, Args: []*Expr{x}}
}

// digestFunction returns the operation that a function without a body stands for.
func digestFunction(f *ssa.Function) string {
	if f == nil || len(f.Blocks) != 0 {
		return ""
	}
	switch {
	case strings.HasPrefix(f.Name(), digestStand):
		return digestOp
	case strings.HasPrefix(f.Name(), arrayStand):
		return arrayBytes
	}
	return ""
}

// digest is the evaluator's version of digestOp.
func digest(text []uint64) []uint64 {
	raw := make([]byte, len(text))
	for i, b := range text {
		raw[i] = byte(b)
	}
	sum := sha256.Sum256(raw)
	out := make([]uint64, 0, len(sum))
	for _, b := range sum {
		out = append(out, uint64(b))
	}
	return out
}

// UsesDigest reports whether p itself, without its callees, makes a checksum.
func (p *Program) UsesDigest() bool {
	return visitExpressions(p, func(e *Expr) bool { return e.Op == digestOp })
}

func holdsBytes(t string) bool {
	c, ok := collectionType(t)
	return ok && c.length >= 0 && c.elem == "uint8"
}
