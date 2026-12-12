// Research prototype: single self-contained fixture file only.
package main

import (
	"bytes"
	"crypto/sha256"
	"fmt"
	"go/ast"
	"go/format"
	"go/parser"
	"go/token"
	"go/types"
	"os"
)

func must(ok bool) {
	if !ok {
		panic("unsupported Go shape")
	}
}
func text(n ast.Node) string {
	var b bytes.Buffer
	if err := format.Node(&b, token.NewFileSet(), n); err != nil {
		panic(err)
	}
	return b.String()
}
func expr(x ast.Expr) string {
	switch v := x.(type) {
	case *ast.Ident:
		a, ok := map[string]string{"c": "a", "u": "b", "r": "c"}[v.Name]
		must(ok)
		return "(.arg ." + a + ")"
	case *ast.BinaryExpr:
		op, ok := map[token.Token]string{token.ADD: "add", token.SUB: "sub"}[v.Op]
		must(ok)
		return "(." + op + " " + expr(v.X) + " " + expr(v.Y) + ")"
	}
	panic("unknown term")
}
func fits(f *ast.FuncDecl) string {
	must(text(f.Type) == "func(c, u, r uint64) bool")
	ss := f.Body.List
	if len(ss) == 2 {
		must(text(ss[0]) == "if u > c {\n\treturn false\n}")
		ss = []ast.Stmt{&ast.ReturnStmt{Results: []ast.Expr{&ast.BinaryExpr{X: &ast.BinaryExpr{X: ast.NewIdent("u"), Op: token.LEQ, Y: ast.NewIdent("c")}, Op: token.LAND, Y: ss[1].(*ast.ReturnStmt).Results[0]}}}}
	}
	must(len(ss) == 1)
	b := ss[0].(*ast.ReturnStmt).Results[0].(*ast.BinaryExpr)
	ret := func(v *ast.BinaryExpr) string {
		must(v.Op == token.LEQ)
		return "(.retLE " + expr(v.X) + " " + expr(v.Y) + ")"
	}
	if b.Op != token.LAND {
		return ret(b)
	}
	l := b.X.(*ast.BinaryExpr)
	must(l.Op == token.LEQ)
	return ".branchLE " + expr(l.X) + " " + expr(l.Y) + " " + ret(b.Y.(*ast.BinaryExpr)) + " .retFalse"
}
func main() {
	src, e := os.ReadFile(os.Args[1])
	if e != nil {
		panic(e)
	}
	fs := token.NewFileSet()
	f, e := parser.ParseFile(fs, "cases.go", src, 0)
	if e != nil {
		panic(e)
	}
	conf := types.Config{Sizes: types.SizesFor("gc", "amd64")}
	p, e := conf.Check("fixtures", fs, []*ast.File{f}, nil)
	if e != nil {
		panic(e)
	}
	for _, s := range []string{"uint64", "uint8", "bool", "false", "true"} {
		must(p.Scope().Lookup(s) == nil)
	}
	fun := map[string]*ast.FuncDecl{}
	for _, d := range f.Decls {
		switch v := d.(type) {
		case *ast.FuncDecl:
			if v.Recv == nil {
				fun[v.Name.Name] = v
			}
		case *ast.GenDecl:
			must(text(v) == "type Pool struct{ A, B uint64 }" || text(v) == "type Pool struct {\n\tA, B uint64\n}")
		}
	}
	fmt.Printf("import Semantics\nimport Loops\nopen Vergo\n-- source sha256 %x\n", sha256.Sum256(src))
	fmt.Println("def extracted : Code :=", fits(fun["Fits"]))
	must(text(fun["Sum8"]) == sumPattern)
	fmt.Println("def sumExtracted (n : Fin 256) := Sum8.run n.val 0 0")
	m := fun["Move"]
	must(text(m.Type) == "func(p Pool, n uint64) (Pool, bool)")
	body := m.Body.List
	must(len(body) == 2)
	g := body[0].(*ast.IfStmt)
	must(g.Init == nil && g.Else == nil && text(g.Body) == "{\n\treturn p, false\n}" && text(body[1]) == "return Pool{p.A - n, p.B + n}, true")
	guard, ok := map[string]string{"p.A < n || n > ^uint64(0)-p.B": "a < n ∨ n > 18446744073709551615 - b", "p.A < n": "a < n"}[text(g.Cond)]
	must(ok)
	fmt.Printf("def transfer (a b n : Nat) : Nat × Nat × Bool := if %s then (a,b,false) else ((a+18446744073709551616-n)%%18446744073709551616,(b+n)%%18446744073709551616,true)\n", guard)
}

const sumPattern = `func Sum8(n uint8) uint8 {
	var s uint8
	for i := uint8(0); i < n; i++ {
		s += i
	}
	return s
}`
