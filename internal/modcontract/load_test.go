package modcontract

import (
	"strings"
	"testing"
)

func TestLoadDependencyContracts(t *testing.T) {
	sel := Selection{Patterns: []string{"./testdata/client"}, GOOS: "linux", GOARCH: "386", Tags: []string{"integration"}}
	src, err := Load(t.Context(), ".", sel)
	if err != nil {
		t.Fatal(err)
	}
	sel.Tags[0] = "mutated"
	if src.Width != 32 || src.Scope.Tests || src.Scope.Tags[0] != "integration" {
		t.Fatalf("selection %+v", src.Scope)
	}
	for _, p := range src.Packages {
		if !strings.HasSuffix(p.PkgPath, "/client") {
			t.Fatalf("client selection expanded to %s", p.ID)
		}
	}
	ds, err := External(src, LowerPredicate)
	if err != nil {
		t.Fatal(err)
	}
	reg, err := Collect(ds, nil)
	if err != nil || len(reg) != 2 {
		t.Fatalf("contracts %v, %v", reg, err)
	}
	for _, name := range []string{"Remaining", "Left"} {
		d := reg[Target{Package: "github.com/nickethier/vergo/internal/modcontract/testdata/quota", Name: name}]
		if len(d.Clauses) != 2 || d.Clauses[0].Kind != Requires || d.Clauses[1].Kind != Ensures || d.Clauses[0].Predicate.Spec().Width != 32 {
			t.Fatalf("incomplete %s: %+v", name, d)
		}
	}
}

func TestLoadRefusesMissingSelection(t *testing.T) {
	for _, sel := range []Selection{{}, {Patterns: []string{"./testdata/missing"}}, {Patterns: []string{"."}, GOARCH: "invalid"}} {
		if _, err := Load(t.Context(), ".", sel); err == nil {
			t.Fatalf("accepted %+v", sel)
		}
	}
}
