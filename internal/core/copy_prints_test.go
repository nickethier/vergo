package core

import (
	"go/ast"
	"go/importer"
	"go/parser"
	"go/token"
	"go/types"
	"strings"
	"testing"
)

// A second copy counts as a repeat of the first only if nothing in it differs.
func TestCopyPrint(t *testing.T) {
	// All copies of a function share the named types of its source, so this has none.
	const source = `package p

import "strings"

type pair = struct{ a, b int }

func f(p pair, xs []string) (n int) {
	for i, x := range xs {
		if y := strings.ToUpper(x); y != "A" && i < 10 {
			n += p.a
		}
	}
	return n + first(3)
}

func first(x int) int { return x }
`
	imports := importer.ForCompiler(token.NewFileSet(), "source", nil)
	printer := &copyPrinter{}
	printOf := func(source, path string, change func(*types.Info)) copyPrint {
		t.Helper()
		fset := token.NewFileSet()
		file, err := parser.ParseFile(fset, "p.go", source, parser.SkipObjectResolution)
		if err != nil {
			t.Fatal(err)
		}
		info := &types.Info{
			Types:        map[ast.Expr]types.TypeAndValue{},
			Instances:    map[*ast.Ident]types.Instance{},
			Defs:         map[*ast.Ident]types.Object{},
			Uses:         map[*ast.Ident]types.Object{},
			Implicits:    map[ast.Node]types.Object{},
			Selections:   map[*ast.SelectorExpr]*types.Selection{},
			FileVersions: map[*ast.File]string{},
		}
		config := types.Config{Importer: imports}
		pkg, err := config.Check(path, fset, []*ast.File{file}, info)
		if err != nil {
			t.Fatal(err)
		}
		if change != nil {
			change(info)
		}
		return printer.print(&copier{info: info, order: []*copyPackage{{pkg: pkg, files: []*ast.File{file}}}})
	}
	want := printOf(source, "p", nil)
	if printOf(source, "p", nil) != want {
		t.Error("two equal copies have different prints")
	}
	for _, change := range [][2]string{
		{"i < 10", "i < 11"},
		{"i < 10", "i > 10"},
		{`"A"`, `"B"`},
		{"+= p.a", "+= p.b"},
		{"+= p.a", "-= p.a"},
		{"ToUpper", "ToLower"},
		{"xs []string) (n int)", "xs []string) (m int)"},
		{"\n\treturn n", "\n\n\treturn n"}, // Reports show positions.
		{"first(3)", "first(4)"},
	} {
		changed := strings.Replace(source, change[0], change[1], 1)
		if change[1] == "xs []string) (m int)" {
			changed = strings.NewReplacer("n +=", "m +=", "return n", "return m").Replace(changed)
		}
		if changed == source {
			t.Fatalf("no %q in the source", change[0])
		}
		if printOf(changed, "p", nil) == want {
			t.Errorf("%q and %q have the same print", change[0], change[1])
		}
	}
	if printOf(source, "q", nil) == want {
		t.Error("the package does not count")
	}
	if printOf(source, "p", func(info *types.Info) {
		for e, tv := range info.Types {
			if lit, ok := e.(*ast.BasicLit); ok && lit.Value == "3" {
				tv.Type = types.Typ[types.Int8]
				info.Types[e] = tv
			}
		}
	}) == want {
		t.Error("the type of an expression does not count")
	}
}
