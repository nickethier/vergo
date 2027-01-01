package condition

import (
	"slices"
	"strings"
	"testing"

	"github.com/nickethier/vergo/internal/condition/testdata/modular"
	"github.com/nickethier/vergo/internal/logic"
	mc "github.com/nickethier/vergo/internal/modcontract"
)

const modularFixtures = "./testdata/modular"

func implementationPlan(t *testing.T, pattern string) (*ModularPlan, *logic.Closure) {
	t.Helper()
	p, err := Implementations(t.Context(), ".", mc.Selection{Patterns: []string{pattern}})
	if err != nil {
		t.Fatal(err)
	}
	c, err := logic.NewClosure(p.Entries)
	if err != nil {
		t.Fatal(err)
	}
	for _, root := range p.Roots {
		if _, origins := c.Lookup(root.Claim); len(origins) == 0 {
			t.Fatalf("missing claim for %+v", root)
		}
	}
	return p, c
}

func TestModularQuota(t *testing.T) {
	p, c := implementationPlan(t, "../modcontract/testdata/quota")
	if len(p.Declarations) != 2 || len(p.Domains) != 2 || len(p.Sources) != 2 || len(p.Roots) != 6 {
		t.Fatalf("incomplete quota plan: %+v", p)
	}
	for _, d := range p.Domains {
		if d.Status != mc.Witnessed || len(d.Witness) != 2 || d.Witness[1] > d.Witness[0] {
			t.Fatalf("invalid domain report: %+v", d)
		}
	}
	for _, s := range p.Sources {
		if !slices.Equal(s.Assumptions, []string{"requires.1"}) {
			t.Fatalf("hidden domain: %+v", s)
		}
	}
	for _, name := range []string{"Remaining", "Left"} {
		safety := map[string]bool{}
		implementations := 0
		for _, root := range p.Roots {
			if root.Owner.Name != name {
				continue
			}
			switch root.Kind {
			case mc.PredicateSafety:
				safety[root.Clause] = true
				goal, _ := c.Lookup(root.Claim)
				spec := goal.Spec()
				if (root.Clause == "requires.1" && len(spec.Assumptions) != 0) || (root.Clause == "ensures.1" && len(spec.Assumptions) != 1) {
					t.Fatalf("incorrect scope for %s: %+v", root.Clause, spec)
				}
				if ok, err := goal.Eval([]uint64{0, 1}); err != nil || !ok {
					t.Fatalf("unsafe predicate on input outside domain: %v, %v", ok, err)
				}
			case mc.Implementation:
				implementations++
				goal, _ := c.Lookup(root.Claim)
				for _, inputs := range [][]uint64{{0, 0}, {0, 1}, {1, 0}, {^uint64(0), 1}, {^uint64(0), ^uint64(0)}} {
					if ok, err := goal.Eval(inputs); err != nil || !ok {
						t.Fatalf("%s%v: %v, %v", name, inputs, ok, err)
					}
				}
			}
		}
		if implementations != 1 || !safety["requires.1"] || !safety["ensures.1"] {
			t.Fatalf("%s: %d implementation roots, safety %v", name, implementations, safety)
		}
	}
}

func TestModularByteImplementations(t *testing.T) {
	p, c := implementationPlan(t, modularFixtures)
	// Six predicate checks, three guarantees, one completion.
	if len(p.Roots) != 10 {
		t.Fatalf("got %d roots, want 10", len(p.Roots))
	}
	results := map[string]*logic.Obligation{}
	var completion *logic.Obligation
	for _, r := range p.Roots {
		if r.Kind == mc.PredicateSafety && r.Owner.Name == "Vacuous" && r.Clause == "requires.1" {
			safe, _ := c.Lookup(r.Claim)
			if ok, err := safe.Eval([]uint64{0}); err != nil || !ok || len(safe.Spec().Assumptions) != 0 {
				t.Fatalf("false requirement is safe to evaluate: %v, %v", ok, err)
			}
		}
		if r.Kind != mc.Implementation {
			continue
		}
		goal, _ := c.Lookup(r.Claim)
		switch r.Owner.Name {
		case "Add":
			results[r.Clause] = goal
		case "Flip":
			completion = goal
		}
	}
	if completion == nil || len(completion.Spec().Assumptions) != 1 || results["ensures.1"] == nil || results["ensures.2"] == nil {
		t.Fatalf("missing guarantees or completion under domain: %+v", p.Roots)
	}
	var empty bool
	for _, d := range p.Domains {
		if d.Target.Name == "Vacuous" {
			empty = d.Status == mc.Empty && len(d.Witness) == 0
		}
	}
	if !empty {
		t.Fatalf("impossible domain not disclosed: %+v", p.Domains)
	}
	// Compare both implications over the full byte domain. At y=0 the
	// second postcondition is false, but its precondition excludes the call.
	for i := range 256 {
		for j := range 256 {
			x, y := uint8(i), uint8(j)
			r := modular.Add(x, y)
			for k, want := range [...]bool{y == 0 || r == x+y, y == 0 || r > x} {
				label := [...]string{"ensures.1", "ensures.2"}[k]
				got, err := results[label].Eval([]uint64{uint64(x), uint64(y)})
				if err != nil || got != want {
					t.Fatalf("Add(%d,%d) %s: %v, %v, want %v", x, y, label, got, err, want)
				}
			}
		}
	}
}

func TestModularPartialRequests(t *testing.T) {
	for name, diagnostic := range map[string]string{"partial": "total scalar", "unsafe": "unsupported"} {
		sel := mc.Selection{Patterns: []string{modularFixtures + "/" + name}}
		if p, err := Implementations(t.Context(), ".", sel); err == nil || p != nil || !strings.Contains(err.Error(), diagnostic) {
			t.Fatalf("expected %s rejection for %s: %+v, %v", diagnostic, name, p, err)
		}
	}
}

func TestModularRegeneration(t *testing.T) {
	p, _ := implementationPlan(t, modularFixtures)
	sel := mc.Selection{Patterns: []string{modularFixtures}}
	if err := p.Validate(t.Context(), ".", sel); err != nil {
		t.Fatal(err)
	}
	if err := p.Validate(t.Context(), ".", mc.Selection{Patterns: []string{modularFixtures}, Tests: true}); err == nil {
		t.Fatal("accepted a different caller selection")
	}
	for name, mutate := range map[string]func(*ModularPlan){
		"origin": func(q *ModularPlan) {
			q.Entries = slices.Clone(q.Entries)
			q.Entries[0].Origin.Site += ":stale"
		},
		"omitted root": func(q *ModularPlan) { q.Roots = q.Roots[1:] },
		"clause": func(q *ModularPlan) {
			q.Roots = slices.Clone(q.Roots)
			q.Roots[0].Clause = "other"
		},
		"width": func(q *ModularPlan) {
			q.Entries = slices.Clone(q.Entries)
			s := q.Entries[0].Claim.Spec()
			if s.Width == 64 {
				s.Width = 32
			} else {
				s.Width = 64
			}
			q.Entries[0].Claim = mustNew(t, s)
		},
		"swapped results": func(q *ModularPlan) {
			q.Roots = slices.Clone(q.Roots)
			var first *mc.Root
			for i := range q.Roots {
				r := &q.Roots[i]
				if r.Owner.Name == "Add" && r.Kind == mc.Implementation {
					if first != nil {
						first.Claim, r.Claim = r.Claim, first.Claim
						return
					}
					first = r
				}
			}
			t.Fatal("missing Add implementation")
		},
		"source": func(q *ModularPlan) {
			q.Sources = slices.Clone(q.Sources)
			q.Sources[0].IR[0] ^= 1
		},
	} {
		q := *p
		mutate(&q)
		if err := q.Validate(t.Context(), ".", sel); err == nil {
			t.Errorf("accepted %s tampering", name)
		}
	}
}
