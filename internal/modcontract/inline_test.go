package modcontract

import (
	"go/ast"
	"go/parser"
	"go/token"
	"go/types"
	"strconv"
	"strings"
	"testing"

	"golang.org/x/tools/go/packages"
)

func inlineSource(t *testing.T, code, tests string) Source {
	t.Helper()
	return inlineWithSpec(t, code, tests, false)
}

func inlineWithSpec(t *testing.T, code, tests string, enabled bool) Source {
	t.Helper()
	fs := token.NewFileSet()
	imports := externalImports{}
	check := func(path string, code, tests string) *packages.Package {
		t.Helper()
		p := &packages.Package{ID: path, PkgPath: path, Fset: fs, TypesInfo: &types.Info{
			Types: map[ast.Expr]types.TypeAndValue{}, Uses: map[*ast.Ident]types.Object{},
			Defs: map[*ast.Ident]types.Object{}, Selections: map[*ast.SelectorExpr]*types.Selection{},
		}}
		add := func(file, src string) {
			f, err := parser.ParseFile(fs, file, src, 0)
			if err != nil {
				t.Fatal(err)
			}
			p.Syntax = append(p.Syntax, f)
		}
		add(path+".go", code)
		if tests != "" {
			add(path+"_test.go", "package app\nimport m \""+MarkerPath+"\"\n"+tests)
		}
		var err error
		p.Types, err = (&types.Config{Importer: imports}).Check(path, fs, p.Syntax, p.TypesInfo)
		if err != nil {
			t.Fatal(err)
		}
		return p
	}
	marker := check(MarkerPath, `package contract
	const Spec=`+strconv.FormatBool(enabled)+`
	type C struct{}
	func(C) Requires(bool)
	func(C) Ensures(bool)
	func(C) For(any)`, "")
	imports[MarkerPath] = marker
	p := check("app", "package app\n"+code, tests)
	p.Imports = imports
	return Source{Packages: []*packages.Package{p}, Width: 64}
}

const inlineImport = "import m \"" + MarkerPath + "\"\n"
const inlineTarget = inlineImport + `
func F(x uint64) (r uint64) {
	if m.Spec {
		var c m.C
		c.Requires(x>0)
		c.Ensures(r==x-1)
	}
	x--
	return x
}`
const externalTarget = `func ContractF(c m.C, input, output uint64) {
	c.Requires(input>0)
	c.Ensures(output==input-1)
}`

func TestInlineEquivalent(t *testing.T) {
	inline, err := Declarations(inlineSource(t, inlineTarget, ""))
	if err != nil {
		t.Fatal(err)
	}
	external, err := Declarations(inlineSource(t, "func F(x uint64) uint64 {return x-1}", externalTarget))
	if err != nil {
		t.Fatal(err)
	}
	target := Target{Package: "app", Name: "F"}
	a, b := inline[target], external[target]
	if len(a.Clauses) != 2 || len(b.Clauses) != 2 || a.At.Filename != "app.go" || b.At.Filename != "app_test.go" {
		t.Fatalf("unexpected declarations %v, %v", a, b)
	}
	for i, c := range a.Clauses {
		d := b.Clauses[i]
		if c.Label != d.Label || c.Kind != d.Kind || c.Predicate.ID() != d.Predicate.ID() || c.At.Filename == d.At.Filename {
			t.Fatalf("clause mismatch: %v, %v", c, d)
		}
	}
	if _, err := Declarations(inlineSource(t, inlineTarget, externalTarget)); err == nil || !strings.Contains(err.Error(), "duplicate contract") {
		t.Fatalf("expected duplicate, got %v", err)
	}
}

func TestInlineRejectsMisplacedMarkers(t *testing.T) {
	for name, body := range map[string]string{
		"guard initializer": "if x++; m.Spec {var c m.C;c.Requires(true)}",
		"else":              "if m.Spec {var c m.C;c.Requires(true)} else {}",
		"indirect":          "if !(!m.Spec) {var c m.C;c.Requires(true)}",
		"unguarded":         "var c m.C;c.Requires(true)",
		"other guard":       "if false {var c m.C;c.Requires(true)}",
		"late":              "x++; if m.Spec {var c m.C;c.Requires(true)}",
		"nested":            "func(){if m.Spec {var c m.C;c.Requires(true)}}()",
		"alias":             "const guard=m.Spec;if guard {var c m.C;c.Requires(true)}",
		"context alias":     "if m.Spec {type Alias=m.C;var c Alias;c.Requires(true)}",
		"initializer":       "if m.Spec {var c m.C=m.C{};c.Requires(true)}",
		"selector":          "if m.Spec {var c m.C;c.For(F);c.Requires(true)}",
		"assignment":        "if m.Spec {var c m.C;x++;c.Requires(true)}",
		"result in domain":  "if m.Spec {var c m.C;c.Requires(r==x)}",
		"go":                "if m.Spec {var c m.C;go c.Requires(true)}",
		"defer":             "if m.Spec {var c m.C;defer c.Requires(true)}",
		"after valid":       "if m.Spec {var c m.C;c.Requires(true)}; _=m.Spec",
	} {
		t.Run(name, func(t *testing.T) {
			code := inlineImport + "func F(x uint64)(r uint64){" + body + ";return x}"
			if _, err := Declarations(inlineSource(t, code, "")); err == nil || !strings.Contains(err.Error(), "app.go:") {
				t.Fatalf("expected marker error, got %v", err)
			}
		})
	}
	for _, code := range []string{
		"var marker=m.C{}.Requires",
		"type Alias=m.C",
		"func F() uint64 {if m.Spec {var c m.C;c.Requires(true)};return 1}",
		"func F() (_ uint64) {if m.Spec {var c m.C;c.Requires(true)};return 1}",
	} {
		if _, err := Declarations(inlineSource(t, inlineImport+code, "")); err == nil {
			t.Errorf("accepted %s", code)
		}
	}
}

func TestInlineRequiresFalseMarker(t *testing.T) {
	if _, err := Declarations(inlineWithSpec(t, inlineTarget, "", true)); err == nil || !strings.Contains(err.Error(), "constant-false") {
		t.Fatalf("accepted executable marker or wrong error: %v", err)
	}
}

func TestInlineReceiver(t *testing.T) {
	code := inlineImport + `
	type Count uint64
	func (x Count) Has(y Count) (ok bool) {
		if m.Spec {
			var c m.C
			c.Ensures(ok==(y<=x))
		}
		return y<=x
	}`
	reg, err := Declarations(inlineSource(t, code, ""))
	if err != nil {
		t.Fatal(err)
	}
	d := reg[Target{Package: "app", Name: "Has", Receiver: "app.Count"}]
	if len(d.Clauses) != 1 || len(d.Clauses[0].Predicate.Spec().Inputs) != 3 {
		t.Fatalf("lost receiver, input or result: %v", d)
	}
}
