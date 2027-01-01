package core_test

import (
	"strings"
	"testing"

	"github.com/nickethier/vergo/internal/core"
)

const sealedFixture = "../../testdata/conformance/m96_sealed"

// Compare compiled functions that call methods of a sealed interface with fresh
// and restored IR and both Lean definitions, for every type and for nil.
func TestSealedInterfaces(t *testing.T) {
	checkPointerValues(t, sealedFixture, "TestNativeSealed", "sealed", map[string]pointerShape{
		"Area":         {pointerPanics, 10},
		"AreaOr":       {pointerPanics, 10},
		"ExportedType": {pointerPanics, 3},
		"Known":        {pointerTotal, 6},
		"Paid":         {pointerPanics, 6},
		"Four":         {pointerPanics, 1},
		"Larger":       {pointerPanics, 20},
		"Largest":      {pointerLoops, 17},
		"Name":         {pointerPanics, 10},
		"NewSquare":    {pointerTotal, 3},
		"Tag":          {pointerTotal, 10},
		"Total":        {pointerLoops, 17},
		"Wide":         {pointerPanics, 10},
		"part.Cost":    {pointerPanics, 10},
	}, "Known")
}

func TestSealedInterfaceUses(t *testing.T) {
	if _, err := core.Load(sealedFixture, ".", "MethodValue"); err == nil || !strings.Contains(err.Error(), "type assertion to an interface") {
		t.Errorf("MethodValue: %v", err)
	}
	// Vergo does not know all types of these interfaces, or cannot follow one of
	// them. The model then lets a call return anything, and claims no list.
	for _, name := range []string{"ExportedField", "GenericType", "LocalType", "NoUnexportedMethod", "Recursive", "UnnamedType"} {
		p, err := core.Load(sealedFixture, ".", name)
		if err != nil {
			t.Errorf("%s: %v", name, err)
			continue
		}
		if d := p.BoundaryDomain(); len(p.UnknownCalls()) == 0 || d.SealedInterfaces || d.TrustedInterfaces {
			t.Errorf("%s: calls %v, %+v", name, p.UnknownCalls(), d)
		}
	}
}

// The report has to say that the list of types is complete. Validate must not
// accept a model that claims it for an interface without this statement.
func TestSealedInterfaceBoundary(t *testing.T) {
	p := evalLoad(t, sealedFixture, ".", "Area")
	if got := core.ModelAssumptions([]*core.Program{p})[core.SealedInterfacesAssumptionKey]; got != core.SealedInterfacesAssumption {
		t.Errorf("Area: got assumption %q", got)
	}
	const key = "record:example.org/vergo/conformance/m96.shape"
	for name, change := range map[string]func(*core.Record){
		"open": func(r *core.Record) { r.Sealed = false },
		"extra type": func(r *core.Record) {
			r.Types = append(r.Types[:len(r.Types):len(r.Types)], core.VariantType{Type: "int"})
		},
	} {
		q := *p
		q.Records = map[string]core.Record{}
		for id, r := range p.Records {
			q.Records[id] = r
		}
		r := q.Records[key]
		change(&r)
		q.Records[key] = r
		if err := core.Validate(&q); err == nil || !strings.Contains(err.Error(), "a value is taken from an interface that may hold another type") {
			t.Errorf("%s: got %v", name, err)
		}
	}
	for _, c := range []struct {
		fixture, name    string
		checked, trusted bool
	}{
		{sealedFixture, "Area", true, false},
		{sealedFixture, "Paid", false, true},
		{sealedFixture, "ExportedAlias", false, true},
		{sealedFixture, "ExportedInterface", false, true},
		{sealedFixture, "Known", false, false},
		{variantFixture, "Cost", false, false},
	} {
		d := evalLoad(t, c.fixture, ".", c.name).BoundaryDomain()
		if d.SealedInterfaces != c.checked || d.TrustedInterfaces != c.trusted {
			t.Errorf("%s: got %+v", c.name, d)
		}
	}
}

// Even a package with no probes can add an implementation. A full scan must
// keep that package and a partial scan must still look outside its roots.
func TestScanEmbeddedInterfaceInSibling(t *testing.T) {
	dir := writeFixture(t, map[string]string{
		"go.mod": "module example.com/store\n\ngo 1.26\n",
		"store.go": `package store
type Fee interface { Amount() int64; isFee() }
type fee struct{}
func (fee) Amount() int64 { return 1 }
func (fee) isFee() {}
func Price(f Fee) int64 { return f.Amount() }
`,
		"local/local.go": `//go:build extra

package local
import "example.com/store"
type Other struct { store.Fee }
`,
	})
	check := func(pattern string, trusted bool) {
		t.Helper()
		r, err := core.Discover(dir, pattern)
		if err != nil || r.Stats.LoadErrors != 0 {
			t.Fatalf("%s: %+v, %v", pattern, r, err)
		}
		for _, p := range r.Packages {
			for _, s := range p.Symbols {
				if s.Selector == "Price" {
					if s.TrustedInterfaces != trusted {
						t.Errorf("%s: expected trusted interfaces %t, got %+v", pattern, trusted, s)
					}
					return
				}
			}
		}
		t.Fatal("missing Price")
	}
	t.Setenv("GOFLAGS", "")
	check("./...", true)
	t.Setenv("GOFLAGS", "-tags=extra")
	check("./...", false)
	check(".", false)
}
