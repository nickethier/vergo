package core

import (
	"go/ast"
	"go/parser"
	"go/types"

	"golang.org/x/tools/go/ssa"
)

// Go converts between strings and characters with functions of its runtime,
// which are not in the source. These functions do what the language says that
// the conversions do. A copy of a function calls them instead.
const runeSource = `package text

func runes(s string) []rune {
	var out []rune
	for _, r := range s {
		out = append(out, r)
	}
	return out
}

func encode(b []byte, r rune) []byte {
	switch {
	case 0 <= r && r < 0x80:
		return append(b, byte(r))
	case 0x80 <= r && r < 0x800:
		return append(b, 0xC0|byte(r>>6), 0x80|byte(r)&0x3F)
	case 0x800 <= r && r < 0xD800 || 0xE000 <= r && r < 0x10000:
		return append(b, 0xE0|byte(r>>12), 0x80|byte(r>>6)&0x3F, 0x80|byte(r)&0x3F)
	case 0x10000 <= r && r <= 0x10FFFF:
		return append(b, 0xF0|byte(r>>18), 0x80|byte(r>>12)&0x3F, 0x80|byte(r>>6)&0x3F, 0x80|byte(r)&0x3F)
	}
	return append(b, 0xEF, 0xBF, 0xBD)
}

func char(r rune) string { return string(encode(nil, r)) }

func chars(rs []rune) string {
	var b []byte
	for _, r := range rs {
		b = encode(b, r)
	}
	return string(b)
}
`

const runeFile = "text.go" // No file of a program has a name without a directory.

// runeStand reports whether f is the function runes. Its result is never nil in Go.
func runeStand(f *ssa.Function) bool {
	return f != nil && f.Pkg != nil && f.Pkg.Pkg.Path() == "text" && f.Name() == "runes" && f.Prog.Fset.Position(f.Pos()).Filename == runeFile
}

var runeSlice = types.NewSlice(types.Typ[types.Int32])

// runeFunction names the function for a conversion between strings and
// characters, or returns "".
func runeFunction(info *types.Info, e ast.Expr) string {
	x, ok := ast.Unparen(e).(*ast.CallExpr)
	if !ok || !info.Types[x.Fun].IsType() || len(x.Args) != 1 || info.Types[x].Value != nil {
		return ""
	}
	return runeConversion(info.TypeOf(x.Args[0]), info.TypeOf(x))
}

func runeConversion(from, to types.Type) string {
	if from == nil || to == nil {
		return ""
	}
	text, list := types.Typ[types.String], runeSlice
	switch {
	case types.Identical(to, list) && types.Identical(types.Default(from), text):
		return "runes"
	case types.Identical(to, text) && types.Identical(from, list):
		return "chars"
	case types.Identical(to, text) && (types.Identical(from, types.Typ[types.Int32]) || types.Identical(from, types.Typ[types.Uint8])):
		return "char"
	}
	return ""
}

// runeCall copies such a conversion, or returns nil.
func (u *copyUnit) runeCall(x *ast.CallExpr) ast.Expr {
	name := runeFunction(u.src.info, x)
	if name == "" {
		return nil
	}
	arg := u.expr(x.Args[0])
	if types.Identical(u.src.info.TypeOf(x.Args[0]), types.Typ[types.Uint8]) {
		arg = u.c.builtin("rune(c)", x.Pos(), arg)
	}
	out := &ast.CallExpr{Fun: u.c.use(u.c.runeFunctions().Lookup(name), x.Pos()), Lparen: x.Lparen, Args: []ast.Expr{arg}, Rparen: x.Rparen}
	u.retype(x, out)
	if name != "runes" || !u.src.storesElements(u.decl, x) {
		return out
	}
	// Vergo follows writes to a slice that the function itself makes.
	none := u.c.use(types.Universe.Lookup("nil"), x.Pos())
	u.c.info.Types[none] = u.c.template("r == nil").operand
	own := u.c.builtin("append(r, r...)", x.Pos(), none, out)
	own.Ellipsis = x.Pos()
	u.c.table.keepsNil[own.Lparen] = true
	return own
}

// storesElements reports whether decl keeps the slice x in a variable and sets
// elements of that variable.
func (src *packageSource) storesElements(decl *ast.FuncDecl, x *ast.CallExpr) bool {
	var kept types.Object
	stored := map[types.Object]bool{}
	ast.Inspect(decl, func(n ast.Node) bool {
		s, ok := n.(*ast.AssignStmt)
		if !ok {
			return true
		}
		for i, e := range s.Lhs {
			if id, ok := e.(*ast.Ident); ok && len(s.Lhs) == len(s.Rhs) && ast.Unparen(s.Rhs[i]) == x {
				kept = src.info.ObjectOf(id)
			}
			if at, ok := ast.Unparen(e).(*ast.IndexExpr); ok {
				if id, ok := ast.Unparen(at.X).(*ast.Ident); ok {
					stored[src.info.ObjectOf(id)] = true
				}
			}
		}
		return true
	})
	return kept != nil && stored[kept]
}

// runeFunctions adds the package of runeSource to the copies.
func (c *copier) runeFunctions() *types.Scope {
	if c.runes == nil {
		file, err := parser.ParseFile(c.fset, runeFile, runeSource, parser.SkipObjectResolution)
		if err != nil {
			panic(err) // The source is a constant.
		}
		pkg, err := (&types.Config{}).Check("text", c.fset, []*ast.File{file}, c.info)
		if err != nil {
			panic(err)
		}
		c.runes = pkg
		c.order = append(c.order, &copyPackage{pkg: pkg, files: []*ast.File{file}})
	}
	return c.runes.Scope()
}
