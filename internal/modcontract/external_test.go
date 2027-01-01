package modcontract

import (
	"fmt"
	"go/ast"
	"go/parser"
	"go/token"
	"go/types"
	"strings"
	"testing"

	"golang.org/x/tools/go/packages"
)

type externalImports map[string]*packages.Package

func (m externalImports) Import(path string) (*types.Package, error) {
	if p := m[path]; p != nil {
		return p.Types, nil
	}
	return nil, fmt.Errorf("missing import %s", path)
}

// Create two type universes for the same production declarations. Test-only
// declarations exist in the variant but not in the ordinary package.
func externalSource(t *testing.T, tests string) Source {
	t.Helper()
	fs := token.NewFileSet()
	imports := externalImports{}
	check := func(path string, src, tests string) *packages.Package {
		t.Helper()
		info := &types.Info{
			Types: map[ast.Expr]types.TypeAndValue{}, Defs: map[*ast.Ident]types.Object{}, Uses: map[*ast.Ident]types.Object{},
			Selections: map[*ast.SelectorExpr]*types.Selection{}, Instances: map[*ast.Ident]types.Instance{},
		}
		p := &packages.Package{ID: path, PkgPath: path, Fset: fs, TypesInfo: info}
		add := func(file, code string) {
			f, err := parser.ParseFile(fs, file, code, 0)
			if err != nil {
				t.Fatal(err)
			}
			p.Syntax = append(p.Syntax, f)
		}
		add(path+".go", src)
		if tests != "" {
			p.ForTest = path
			p.ID += " [test]"
			add(path+"_test.go", "package app\nimport mark \""+MarkerPath+"\"\n"+tests)
		}
		var err error
		p.Types, err = (&types.Config{Importer: imports}).Check(path, fs, p.Syntax, info)
		if err != nil {
			t.Fatal(err)
		}
		return p
	}
	imports[MarkerPath] = check(MarkerPath, `package contract
	type C struct{}
	func(C) For(any)
	func(C) Requires(bool)
	func(C) Ensures(bool)`, "")
	imports["lib"] = check("lib", "package lib; func F(uint64) uint64", "")
	const src = `package app
	func F(uint64) uint64
	func Generic[T any](x T) T {return x}
	type Count uint64
	func (Count) Has() bool
	var dynamic = F
	var count Count`
	prod := check("app", src, "")
	variant := check("app", src, tests)
	variant.Imports = imports
	return Source{Packages: []*packages.Package{prod}, Dependencies: []*packages.Package{variant}, Width: 64}
}

func TestExternalTargets(t *testing.T) {
	src := externalSource(t, `
	import renamed "lib"
	type Fake struct{}
	func ContractUnrelated(c Fake) {}
	func ContractF(c mark.C, a, b uint64) {
		c.For(renamed.F)
		c.Requires(a>0)
		c.Requires(a<9)
		c.Ensures(b==a)
	}
	func Contract(c mark.C, a Count, b bool) {
		c.For(Count.Has)
		c.Ensures(b==(a>0))
	}
	func ContractIdentity(c mark.C, x, y uint64) {
		c.For(Generic[uint64])
		c.Ensures(y==x)
	}`)
	ds, err := External(src, LowerPredicate)
	if err != nil {
		t.Fatal(err)
	}
	reg, err := Collect(ds, nil)
	if err != nil {
		t.Fatal(err)
	}
	if len(reg) != 3 || reg[Target{Package: "app", Name: "Has", Receiver: "app.Count"}].Clauses == nil ||
		reg[Target{Package: "app", Name: "Generic", Instance: "uint64"}].Clauses == nil {
		t.Fatalf("unexpected registry: %v", reg)
	}
	cs := reg[Target{Package: "lib", Name: "F"}].Clauses
	if len(cs) != 3 || cs[1].Label != "requires.2" || cs[2].Label != "ensures.1" || cs[1].At.Filename != "app_test.go" || cs[1].At.Line >= cs[2].At.Line {
		t.Fatalf("unexpected clauses: %v", cs)
	}
}

func TestExternalRejections(t *testing.T) {
	for name, body := range map[string]string{
		"empty":                        "",
		"defer":                        "defer c.Requires(true)",
		"go":                           "go c.Requires(true)",
		"callback":                     "func(){c.Requires(true)}()",
		"method alias":                 "f:=c.Requires; f(true)",
		"context copy":                 "ctx:=c;ctx.Requires(true)",
		"shadow":                       "{c:=mark.C{}; c.Requires(true)}",
		"escape":                       "_ = &c; c.Requires(true)",
		"late":                         "c.Requires(true); c.For(F)",
		"duplicate":                    "c.For(F); c.For(F); c.Requires(true)",
		"dynamic with matching suffix": "c.For(dynamic); c.Requires(true)",
		"bound method":                 "c.For(count.Has); c.Requires(true)",
		"result in precondition":       "c.Requires(y==x)",
	} {
		t.Run(name, func(t *testing.T) {
			src := externalSource(t, "func ContractF(c mark.C,x,y uint64){"+body+"}")
			if _, err := External(src, LowerPredicate); err == nil || !strings.Contains(err.Error(), "app_test.go") {
				t.Fatalf("expected source diagnostic, got %v", err)
			}
		})
	}
}

func TestExternalOwners(t *testing.T) {
	for want, tests := range map[string]string{
		"duplicate contract": `
		func ContractF(c mark.C,x,y uint64){c.Requires(true)}
		func ContractAlt(c mark.C,x,y uint64){c.For(F);c.Requires(true)}`,
		"not a production": `
		func testOnly(uint64)uint64
		func ContracttestOnly(c mark.C,x,y uint64){c.Requires(true)}`,
		"no matching": `func ContractAbsent(c mark.C,x,y uint64){c.Requires(true)}`,
	} {
		if _, err := External(externalSource(t, tests), LowerPredicate); err == nil || !strings.Contains(err.Error(), want) {
			t.Fatalf("expected %q, got %v", want, err)
		}
	}
}
