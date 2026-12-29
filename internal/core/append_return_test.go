package core_test

import (
	"go/ast"
	"go/parser"
	"go/token"
	"go/types"
	"slices"
	"testing"

	"golang.org/x/tools/go/packages"
)

// Go 1.26 and 1.27 compile this wrongly if they inline f:
//
//	return f(func() { out = append(out, x) }), out
//
// The compiler moves out to the heap before the call, so what the call appends
// stays on the stack, and later calls overwrite it. No code of Vergo may
// use a slice next to a call that changes it.
func TestNoAppendBesideResult(t *testing.T) {
	t.Setenv("GOWORK", "") // use go.work, for the library in pkg
	ps, err := packages.Load(&packages.Config{Mode: packages.LoadSyntax, Dir: "../..", Tests: true}, "./...", "./pkg/...")
	if err != nil {
		t.Fatal(err)
	}
	if len(ps) < 10 {
		t.Fatalf("loaded %d packages", len(ps))
	}
	for _, p := range ps {
		for _, e := range p.Errors {
			t.Fatal(e)
		}
		for _, f := range p.Syntax {
			for _, pos := range appendsBesideResult(p.TypesInfo, f) {
				t.Errorf("%s: call the function in a statement of its own", p.Fset.Position(pos))
			}
		}
	}
}

func TestAppendBesideResult(t *testing.T) {
	const src = `package p
func each(f func(int)) int { f(1); return 1 }
func pair(int, []int) {}
func literal() (int, []int) { var s []int; return each(func(i int) { s = append(s, i) }), s }
func named() (int, []int) { var s []int; f := func(i int) { s = append(s, i) }; return each(f), s }
func argument() { var s []int; pair(each(func(i int) { s = append(s, i) }), s) }
func apart() (int, []int) { var s []int; n := each(func(i int) { s = append(s, i) }); return n, s }
func other() (int, []int) { var s, r []int; return each(func(i int) { r = append(r, i) }), s }
`
	fset := token.NewFileSet()
	f, err := parser.ParseFile(fset, "p.go", src, 0)
	if err != nil {
		t.Fatal(err)
	}
	info := &types.Info{Defs: map[*ast.Ident]types.Object{}, Uses: map[*ast.Ident]types.Object{}}
	if _, err := new(types.Config).Check("p", fset, []*ast.File{f}, info); err != nil {
		t.Fatal(err)
	}
	var lines []int
	for _, pos := range appendsBesideResult(info, f) {
		lines = append(lines, fset.Position(pos).Line)
	}
	if !slices.Equal(lines, []int{4, 5, 6}) {
		t.Fatalf("found lines %v, want 4, 5 and 6", lines)
	}
}

// appendsBesideResult finds lists of results, values or arguments that hold a
// slice variable and a call with a function literal that assigns to it.
func appendsBesideResult(info *types.Info, f *ast.File) []token.Pos {
	named := map[types.Object]ast.Expr{}
	ast.Inspect(f, func(n ast.Node) bool {
		if a, ok := n.(*ast.AssignStmt); ok && len(a.Lhs) == len(a.Rhs) {
			for i, e := range a.Lhs {
				id, ok := e.(*ast.Ident)
				if _, lit := a.Rhs[i].(*ast.FuncLit); ok && lit {
					named[info.ObjectOf(id)] = a.Rhs[i]
				}
			}
		}
		return true
	})
	assigns := func(e ast.Expr, vars map[types.Object]bool) (found bool) {
		if id, ok := e.(*ast.Ident); ok && named[info.Uses[id]] != nil {
			e = named[info.Uses[id]]
		}
		lit, ok := e.(*ast.FuncLit)
		if !ok {
			return false
		}
		ast.Inspect(lit, func(n ast.Node) bool {
			if a, ok := n.(*ast.AssignStmt); ok {
				for _, e := range a.Lhs {
					id, ok := e.(*ast.Ident)
					found = found || ok && vars[info.Uses[id]]
				}
			}
			return true
		})
		return found
	}
	var out []token.Pos
	ast.Inspect(f, func(n ast.Node) bool {
		var list []ast.Expr
		switch x := n.(type) {
		case *ast.ReturnStmt:
			list = x.Results
		case *ast.AssignStmt:
			list = x.Rhs
		case *ast.CallExpr:
			list = x.Args
		}
		vars := map[types.Object]bool{}
		for _, e := range list {
			if id, ok := e.(*ast.Ident); ok {
				if o, ok := info.Uses[id].(*types.Var); ok {
					if _, slice := o.Type().Underlying().(*types.Slice); slice {
						vars[o] = true
					}
				}
			}
		}
		found := false
		for _, e := range list {
			ast.Inspect(e, func(n ast.Node) bool {
				if c, ok := n.(*ast.CallExpr); ok {
					found = found || assigns(c.Fun, vars)
					for _, arg := range c.Args {
						found = found || assigns(arg, vars)
					}
				}
				return true
			})
		}
		if found {
			out = append(out, n.Pos())
		}
		return true
	})
	return out
}
