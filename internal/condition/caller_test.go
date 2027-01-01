package condition

import (
	"slices"
	"testing"

	"github.com/nickethier/vergo/internal/logic"
	mc "github.com/nickethier/vergo/internal/modcontract"
)

func quotaSelection() mc.Selection {
	const base = "../modcontract/testdata/"
	return mc.Selection{Patterns: []string{base + "quota", base + "client", base + "mutants"}}
}

func callerPlan(t *testing.T, sel mc.Selection) (*CallerPlan, *logic.Closure) {
	t.Helper()
	p, err := Callers(t.Context(), ".", sel)
	if err != nil {
		t.Fatal(err)
	}
	c, err := logic.NewClosure(p.Entries)
	if err != nil {
		t.Fatal(err)
	}
	if len(p.Inventory.Gaps) != 0 || len(p.Occurrences) != len(p.Roots) {
		t.Fatalf("gaps %v, got %d roots for %d occurrences", p.Inventory.Gaps, len(p.Roots), len(p.Occurrences))
	}
	for _, r := range p.Roots {
		if r.Kind != mc.Caller || r.Site == nil || r.Clause != "requires.1" || !r.Site.At.IsValid() {
			t.Fatalf("incomplete caller root: %+v", r)
		}
		if _, origins := c.Lookup(r.Claim); len(origins) == 0 {
			t.Fatalf("missing claim: %+v", r)
		}
	}
	return p, c
}

func TestCallerQuota(t *testing.T) {
	p, c := callerPlan(t, quotaSelection())
	if len(p.Inventory.Sites) != 9 || len(p.Occurrences) != 10 {
		t.Fatalf("got %d direct sites, %d expanded occurrences", len(p.Inventory.Sites), len(p.Occurrences))
	}
	// A single source call inside Left is instantiated both in its own
	// domain and on the guarded branch of the cross-package caller.
	type site struct {
		owner, caller string
		ordinal       int
	}
	expected := map[site]bool{
		{"CanAllocate", "CanAllocate", 0}: true,
		{"Allocate", "Allocate", 0}:       true,
		{"Allocate", "Allocate", 1}:       true,
		{"Left", "Left", 0}:               true,
		{"Guarded", "Guarded", 0}:         true,
		{"Guarded", "Left", 0}:            true,
		{"Available", "Available", 0}:     true,
		{"Reversed", "Reversed", 0}:       true,
		{"Swapped", "Swapped", 0}:         true,
		{"Discard", "Discard", 0}:         true,
	}
	ids := map[string]logic.ID{}
	max := ^uint64(0)
	for _, r := range p.Roots {
		key := site{r.Owner.Name, r.Site.Caller.Name, r.Site.Ordinal}
		if !expected[key] {
			t.Fatalf("unexpected or repeated site: %+v", key)
		}
		delete(expected, key)
		callee := "Remaining"
		if r.Site.Caller.Name == "Guarded" {
			callee = "Left"
		}
		if r.Site.Callee.Name != callee {
			t.Fatalf("wrong callee for %+v", r.Site)
		}
		ids[r.Owner.Name] = r.Claim
		goal, _ := c.Lookup(r.Claim)
		for _, row := range [][3]uint64{{0, 0, 0}, {1, 0, 1}, {0, 1, 0}, {10, 3, 8}, {max, max - 1, 1}, {max, max, 1}, {max, 1, max}} {
			limit, used := row[0], row[1]
			inputs := row[:2]
			want := true
			switch r.Owner.Name {
			case "Allocate", "CanAllocate":
				inputs = row[:]
			case "Available", "Discard", "Reversed":
				want = used <= limit
			case "Swapped":
				// The call is skipped when used > limit. Otherwise
				// it asks for Remaining(used, limit).
				want = limit <= used
			}
			if got, err := goal.Eval(inputs); err != nil || got != want {
				t.Fatalf("%+v at %v: %v, %v, want %v", key, inputs, got, err, want)
			}
		}
	}
	if len(expected) != 0 {
		t.Fatalf("lost caller sites: %v", expected)
	}
	_, origins := c.Lookup(ids["Available"])
	if ids["Available"] != ids["Discard"] || ids["Available"] != ids["Reversed"] || len(origins) < 3 {
		t.Fatalf("shared obligation lost provenance: %v", origins)
	}
}

func TestCallerBeforePanicAndSplit(t *testing.T) {
	p, c := callerPlan(t, mc.Selection{Patterns: []string{"./testdata/callers"}})
	if len(p.Inventory.Sites) != 3 || len(p.Roots) != 3 {
		t.Fatalf("got %d sites, %d claims", len(p.Inventory.Sites), len(p.Roots))
	}
	seen := map[mc.Site]bool{}
	for _, r := range p.Roots {
		if seen[*r.Site] {
			t.Fatalf("duplicate: %+v", r.Site)
		}
		seen[*r.Site] = true
		goal, _ := c.Lookup(r.Claim)
		switch r.Owner.Name {
		case "After":
			if got, err := goal.Eval([]uint64{0, 1}); err != nil || got {
				t.Fatalf("later panic hid earlier violation: %v, %v", got, err)
			}
		case "Split":
			for _, left := range []uint64{0, 1} {
				// Only the taken branch may fail the precondition.
				taken := left == 1 && r.Site.Ordinal == 0 || left == 0 && r.Site.Ordinal == 1
				want := !taken
				if got, err := goal.Eval([]uint64{left, 0, 1}); err != nil || got != want {
					t.Fatalf("branch %d at %+v: %v, %v, want %v", left, r.Site, got, err, want)
				}
			}
		default:
			t.Fatalf("unexpected caller: %v", r.Owner)
		}
	}
}

func TestCallerRegeneration(t *testing.T) {
	sel := quotaSelection()
	sel.Patterns = append(sel.Patterns, "./testdata/callers")
	p, _ := callerPlan(t, sel)
	if err := p.Validate(t.Context(), ".", sel); err != nil {
		t.Fatal(err)
	}
	if err := p.Validate(t.Context(), ".", mc.Selection{Patterns: sel.Patterns[:1]}); err == nil {
		t.Fatal("accepted narrowed build")
	}
	for name, mutate := range map[string]func(*CallerPlan){
		"origin": func(q *CallerPlan) { q.Entries = slices.Clone(q.Entries); q.Entries[0].Origin.Site += ":stale" },
		"path":   func(q *CallerPlan) { q.Occurrences = slices.Clone(q.Occurrences); q.Occurrences[0].Path += ".no" },
		"missing branch": func(q *CallerPlan) {
			q.Roots = slices.DeleteFunc(slices.Clone(q.Roots), func(r mc.Root) bool {
				return r.Owner.Name == "Split" && r.Site.Ordinal == 1
			})
		},
		"missing site": func(q *CallerPlan) { q.Inventory.Sites = q.Inventory.Sites[1:] },
	} {
		q := *p
		mutate(&q)
		if err := q.Validate(t.Context(), ".", sel); err == nil {
			t.Errorf("accepted stale %s", name)
		}
	}
}
