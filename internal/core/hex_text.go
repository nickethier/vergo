package core

import (
	"go/ast"
	"go/constant"
	"go/parser"
	"go/types"
)

// hex.EncodeToString makes a slice and writes two bytes to it for each byte of
// its argument. A copy calls a function that appends them instead, which makes
// the same text and never writes to a slice at a place that needs a check.
const hexSource = `package text

func hexText(src string) string {
	const digits = "0123456789abcdef"
	var out []byte
	for i := 0; i < len(src); i++ {
		out = append(out, digits[src[i]>>4], digits[src[i]&0x0f])
	}
	return string(out)
}`

// hexBodies is the source that hexSource replaces. Vergo does not replace it if
// its Go release has another one.
var hexBodies = map[string]string{
	"EncodeToString": `{dst := make([]byte, EncodedLen(len(src))); Encode(dst, src); return string(dst)}`,
	"EncodedLen":     `{return n * 2}`,
	"Encode":         `{j := 0; for _, v := range src {dst[j] = hextable[v>>4]; dst[j+1] = hextable[v&0x0f]; j += 2}; return len(src) * 2}`,
}

func hexCall(info *types.Info, n ast.Node) *types.Func {
	c, ok := n.(*ast.CallExpr)
	if !ok {
		return nil
	}
	s, ok := ast.Unparen(c.Fun).(*ast.SelectorExpr)
	if !ok {
		return nil
	}
	f, ok := info.Uses[s.Sel].(*types.Func)
	if !ok || f.Pkg() == nil || f.Pkg().Path() != "encoding/hex" || f.Name() != "EncodeToString" {
		return nil
	}
	return f
}

// knowsHex reports whether package encoding/hex has the source above.
func (t *sourceTable) knowsHex(p *types.Package) bool {
	table, ok := p.Scope().Lookup("hextable").(*types.Const)
	if !ok || constant.StringVal(table.Val()) != "0123456789abcdef" {
		return false
	}
	for name, body := range hexBodies {
		f, _ := p.Scope().Lookup(name).(*types.Func)
		if f == nil {
			return false
		}
		if _, decl := t.declaration(f); decl == nil || sourceKey(decl.Body) != builderKey(body) {
			return false
		}
	}
	return true
}

// hexExpr copies a call of hex.EncodeToString, or returns nil.
func (u *copyUnit) hexExpr(x *ast.CallExpr) ast.Expr {
	f := hexCall(u.src.info, x)
	if f == nil || !u.c.table.knowsHex(f.Pkg()) {
		return nil
	}
	pos := x.Pos()
	text := u.c.builtin("string(b)", pos, u.expr(x.Args[0]))
	out := &ast.CallExpr{Fun: u.c.use(u.c.hexText(u), pos), Lparen: pos, Args: []ast.Expr{text}, Rparen: pos}
	u.c.info.Types[out] = types.TypeAndValue{Type: types.Typ[types.String]}
	return out
}

// hexText adds the function in hexSource to the package of u.
func (c *copier) hexText(u *copyUnit) *types.Func {
	if u.pkg.hexText != nil {
		return u.pkg.hexText
	}
	file, err := parser.ParseFile(c.fset, "hex.go", hexSource, 0)
	if err != nil {
		panic(err)
	}
	if _, err := new(types.Config).Check("text", c.fset, []*ast.File{file}, c.info); err != nil {
		panic(err)
	}
	decl := file.Decls[0].(*ast.FuncDecl)
	old := c.info.Defs[decl.Name].(*types.Func)
	f := types.NewFunc(old.Pos(), u.pkg.pkg, u.pkg.unique("hex·text"), old.Signature())
	decl.Name = c.definition(f)
	c.add(u.pkg, u.src, u.decl, decl)
	u.pkg.hexText = f
	return f
}
