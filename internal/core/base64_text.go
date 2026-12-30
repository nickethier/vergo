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

// The method EncodeToString of the four encodings in package encoding/base64
// makes a slice and writes to it, with an alphabet and a padding character that
// it reads from the encoding. A copy calls a function that appends the characters
// instead, as hex_text.go does for hexadecimal text. TestBase64Stand compares
// these functions with Go for every block of up to three bytes.
const base64Source = `package text

func base64Text(src string) string {
	const digits = "ABCDEFGHIJKLMNOPQRSTUVWXYZabcdefghijklmnopqrstuvwxyz0123456789+/"
	var out []byte
	for len(src) >= 3 {
		a, b, c := src[0], src[1], src[2]
		out = append(out, digits[a>>2], digits[a&3<<4|b>>4], digits[b&15<<2|c>>6], digits[c&63])
		src = src[3:]
	}
	if len(src) == 1 {
		out = append(out, digits[src[0]>>2], digits[src[0]&3<<4], '=', '=')
	}
	if len(src) == 2 {
		out = append(out, digits[src[0]>>2], digits[src[0]&3<<4|src[1]>>4], digits[src[1]&15<<2], '=')
	}
	return string(out)
}`

// base64Encodings has the source of the function for each encoding.
var base64Encodings = map[string]string{
	"StdEncoding":    base64Source,
	"URLEncoding":    base64URL.Replace(base64Source),
	"RawStdEncoding": base64Raw.Replace(base64Source),
	"RawURLEncoding": base64URL.Replace(base64Raw.Replace(base64Source)),
}

var (
	base64URL = strings.NewReplacer("+/", "-_")
	base64Raw = strings.NewReplacer(", '=', '='", "", ", '='", "")
)

// base64Variables are the declarations of the encodings.
var base64Variables = map[string]string{
	"StdEncoding":    `NewEncoding("ABCDEFGHIJKLMNOPQRSTUVWXYZabcdefghijklmnopqrstuvwxyz0123456789+/")`,
	"URLEncoding":    `NewEncoding("ABCDEFGHIJKLMNOPQRSTUVWXYZabcdefghijklmnopqrstuvwxyz0123456789-_")`,
	"RawStdEncoding": `StdEncoding.WithPadding(NoPadding)`,
	"RawURLEncoding": `URLEncoding.WithPadding(NoPadding)`,
}

// base64Bodies is the source that base64Source replaces. Go 1.26 and 1.27 have
// another Encode each. Vergo replaces no other source.
var base64Bodies = map[string][]string{
	"NewEncoding": {`{
		if len(encoder) != 64 {panic("encoding alphabet is not 64-bytes long")}
		e := new(Encoding); e.padChar = StdPadding; copy(e.encode[:], encoder); copy(e.decodeMap[:], decodeMapInitialize)
		for i := 0; i < len(encoder); i++ {
			switch {
			case encoder[i] == '\n' || encoder[i] == '\r': panic("encoding alphabet contains newline character")
			case e.decodeMap[encoder[i]] != invalidIndex: panic("encoding alphabet includes duplicate symbols")
			}
			e.decodeMap[encoder[i]] = uint8(i)
		}
		return e
	}`},
	"Encoding.WithPadding": {`{
		switch {
		case padding < NoPadding || padding == '\r' || padding == '\n' || padding > 0xff: panic("invalid padding")
		case padding != NoPadding && enc.decodeMap[byte(padding)] != invalidIndex: panic("padding contained in alphabet")
		}
		enc.padChar = padding
		return &enc
	}`},
	"Encoding.EncodeToString": {`{buf := make([]byte, enc.EncodedLen(len(src))); enc.Encode(buf, src); return string(buf)}`},
	"Encoding.EncodedLen":     {`{if enc.padChar == NoPadding {return n/3*4 + (n%3*8+5)/6}; return (n + 2) / 3 * 4}`},
	"Encoding.Encode": {`{
		if len(src) == 0 {return}
		_ = enc.encode
		for len(src) >= 3 {
			val := uint(src[0])<<16 | uint(src[1])<<8 | uint(src[2])
			_ = dst[3]
			dst[0] = enc.encode[val>>18&0x3F]
			dst[1] = enc.encode[val>>12&0x3F]
			dst[2] = enc.encode[val>>6&0x3F]
			dst[3] = enc.encode[val&0x3F]
			src = src[3:]
			dst = dst[4:]
		}
		switch len(src) {
		case 0: return
		case 1:
			val := uint(src[0]) << 16
			dst[0] = enc.encode[val>>18&0x3F]
			dst[1] = enc.encode[val>>12&0x3F]
			if enc.padChar != NoPadding {
				dst[2] = byte(enc.padChar)
				dst[3] = byte(enc.padChar)
			}
		case 2:
			val := uint(src[0])<<16 | uint(src[1])<<8
			dst[0] = enc.encode[val>>18&0x3F]
			dst[1] = enc.encode[val>>12&0x3F]
			dst[2] = enc.encode[val>>6&0x3F]
			if enc.padChar != NoPadding {dst[3] = byte(enc.padChar)}
		}
	}`, `{
		if len(src) == 0 {return}
		_ = enc.encode
		di, si := 0, 0
		n := (len(src) / 3) * 3
		for si < n {
			val := uint(src[si+0])<<16 | uint(src[si+1])<<8 | uint(src[si+2])
			dst[di+0] = enc.encode[val>>18&0x3F]
			dst[di+1] = enc.encode[val>>12&0x3F]
			dst[di+2] = enc.encode[val>>6&0x3F]
			dst[di+3] = enc.encode[val&0x3F]
			si += 3
			di += 4
		}
		remain := len(src) - si
		if remain == 0 {return}
		val := uint(src[si+0]) << 16
		if remain == 2 {val |= uint(src[si+1]) << 8}
		dst[di+0] = enc.encode[val>>18&0x3F]
		dst[di+1] = enc.encode[val>>12&0x3F]
		switch remain {
		case 2:
			dst[di+2] = enc.encode[val>>6&0x3F]
			if enc.padChar != NoPadding {dst[di+3] = byte(enc.padChar)}
		case 1:
			if enc.padChar != NoPadding {
				dst[di+2] = byte(enc.padChar)
				dst[di+3] = byte(enc.padChar)
			}
		}
	}`},
}

// base64Call returns the encoding whose method EncodeToString n calls, or nil.
func base64Call(info *types.Info, n ast.Node) *types.Var {
	c, ok := n.(*ast.CallExpr)
	if !ok {
		return nil
	}
	s, ok := ast.Unparen(c.Fun).(*ast.SelectorExpr)
	if !ok {
		return nil
	}
	f, ok := info.Uses[s.Sel].(*types.Func)
	if !ok || f.FullName() != "(*encoding/base64.Encoding).EncodeToString" {
		return nil
	}
	v := libraryVariable(info, s.X)
	if v == nil || v.Pkg() != f.Pkg() || base64Encodings[v.Name()] == "" {
		return nil
	}
	return v
}

// knowsBase64 reports whether package encoding/base64 has the source above.
func (t *sourceTable) knowsBase64(p *types.Package) bool {
	if t.base64 != nil {
		return *t.base64
	}
	known := t.packages[p] != nil && sameBase64(p, t.packages[p]) && !t.setsEncoding(p)
	t.base64 = &known
	return known
}

// setsEncoding reports whether a package besides p can replace an encoding behind
// a pointer, as in *e = *base64.StdEncoding. The fields are private to p.
func (t *sourceTable) setsEncoding(p *types.Package) bool {
	encoding := p.Scope().Lookup("Encoding").Type()
	found := false
	for other, src := range t.packages {
		if other == p {
			continue
		}
		set := func(e ast.Expr) {
			if e != nil {
				star, ok := ast.Unparen(e).(*ast.StarExpr)
				found = found || ok && types.Identical(src.info.TypeOf(star), encoding)
			}
		}
		for _, file := range src.syntax {
			ast.Inspect(file, func(n ast.Node) bool {
				switch x := n.(type) {
				case *ast.AssignStmt:
					for _, e := range x.Lhs {
						set(e)
					}
				case *ast.RangeStmt:
					set(x.Key)
					set(x.Value)
				}
				return !found
			})
		}
	}
	return found
}

func sameBase64(p *types.Package, src *packageSource) bool {
	for name, value := range map[string]int64{"StdPadding": '=', "NoPadding": -1} {
		c, ok := p.Scope().Lookup(name).(*types.Const)
		if !ok || !constant.Compare(c.Val(), token.EQL, constant.MakeInt64(value)) {
			return false
		}
	}
	// Go only copies this table. It decides which alphabets make NewEncoding panic.
	c, ok := p.Scope().Lookup("decodeMapInitialize").(*types.Const)
	if !ok || constant.StringVal(c.Val()) != strings.Repeat("\xff", 256) {
		return false
	}
	src.prepare()
	functions, variables := 0, 0
	for f, decl := range src.decls {
		name := f.Name()
		if recv := f.Signature().Recv(); recv != nil {
			named, ok := types.Unalias(derefType(recv.Type())).(*types.Named)
			if !ok {
				return false
			}
			name = named.Obj().Name() + "." + name
		}
		if bodies := base64Bodies[name]; bodies != nil {
			key := sourceKey(decl.Body)
			if !slices.ContainsFunc(bodies, func(body string) bool { return key == builderKey(body) }) {
				return false
			}
			functions++
		}
	}
	for _, set := range src.info.InitOrder {
		if want := base64Variables[set.Lhs[0].Name()]; want != "" {
			var out strings.Builder
			if err := printer.Fprint(&out, token.NewFileSet(), set.Rhs); err != nil || builderKey(out.String()) != builderKey(want) {
				return false
			}
			variables++
		}
	}
	return functions == len(base64Bodies) && variables == len(base64Variables)
}

// base64Expr copies a call of the method EncodeToString, or returns nil.
func (u *copyUnit) base64Expr(x *ast.CallExpr) ast.Expr {
	v := base64Call(u.src.info, x)
	if v == nil || !u.c.table.knowsBase64(v.Pkg()) || u.c.changes(v) != "" {
		return nil
	}
	u.c.reads = append(u.c.reads, variableName(v))
	pos := x.Pos()
	text := u.c.builtin("string(b)", pos, u.expr(x.Args[0]))
	out := &ast.CallExpr{Fun: u.c.use(u.c.base64Text(u, v.Name()), pos), Lparen: pos, Args: []ast.Expr{text}, Rparen: pos}
	u.c.info.Types[out] = types.TypeAndValue{Type: types.Typ[types.String]}
	return out
}

// base64Text adds the function for an encoding to the package of u.
func (c *copier) base64Text(u *copyUnit, encoding string) *types.Func {
	if f := u.pkg.base64Texts[encoding]; f != nil {
		return f
	}
	if u.pkg.base64Texts == nil {
		u.pkg.base64Texts = map[string]*types.Func{}
	}
	f := c.stand(u, "base64·"+encoding, base64Encodings[encoding])
	u.pkg.base64Texts[encoding] = f
	return f
}

// stand adds the function that source declares to the package of u.
func (c *copier) stand(u *copyUnit, name, source string) *types.Func {
	file, err := parser.ParseFile(c.fset, name+".go", source, 0)
	if err != nil {
		panic(err)
	}
	if _, err := new(types.Config).Check("text", c.fset, []*ast.File{file}, c.info); err != nil {
		panic(err)
	}
	decl := file.Decls[0].(*ast.FuncDecl)
	old := c.info.Defs[decl.Name].(*types.Func)
	f := types.NewFunc(old.Pos(), u.pkg.pkg, u.pkg.unique(name), old.Signature())
	decl.Name = c.definition(f)
	c.add(u.pkg, u.src, u.decl, decl)
	return f
}
