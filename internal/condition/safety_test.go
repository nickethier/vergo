package condition

import (
	"errors"
	"slices"
	"testing"

	"github.com/nickethier/vergo/internal/condition/testdata/safety"
	"github.com/nickethier/vergo/internal/core"
	mc "github.com/nickethier/vergo/internal/modcontract"
)

var safetySelection = mc.Selection{Patterns: []string{"./testdata/safety"}}

func nativeSafe(fn func()) (ok bool) {
	defer func() {
		if recover() != nil {
			ok = false
		}
	}()
	fn()
	return true
}

func TestSafetyExecution(t *testing.T) {
	p, err := Safety(t.Context(), ".", safetySelection)
	if err != nil {
		t.Fatal(err)
	}
	if len(p.Gaps) != 0 || len(p.Sites) != 8 || len(p.Sources) != 8 {
		t.Fatalf("sites=%+v gaps=%+v", p.Sites, p.Gaps)
	}
	byName := map[string][]SafetySite{}
	for _, s := range p.Sites {
		if s.At.File != "safety.go" || s.At.Line == 0 || s.At.Column == 0 || s.Path == "" {
			t.Fatalf("missing source location: %+v", s)
		}
		byName[s.Owner.Name] = append(byName[s.Owner.Name], s)
	}
	src, err := mc.Load(t.Context(), ".", safetySelection)
	if err != nil {
		t.Fatal(err)
	}
	if _, err := mc.Prepare(src); err != nil {
		t.Fatal(err)
	}
	for name, fn := range map[string]func(uint8, uint8){
		"Guarded":   func(x, y uint8) { safety.Guarded(x, y) },
		"Reversed":  func(x, y uint8) { safety.Reversed(x, y) },
		"Remainder": func(x, y uint8) { safety.Remainder(x, y) },
		"Argument":  func(x, y uint8) { safety.Argument(x, y) },
		"Ordered":   func(x, y uint8) { safety.Ordered(x, y) },
	} {
		sites := byName[name]
		if len(sites) == 0 {
			t.Fatalf("missing %s", name)
		}
		prog, err := extractProgram(src, sites[0].Owner)
		if err != nil {
			t.Fatal(err)
		}
		for i := range 256 {
			for j := range 256 {
				x, y := uint8(i), uint8(j)
				want := nativeSafe(func() { fn(x, y) })
				ok := true
				for _, site := range sites {
					holds, err := site.Goal.Eval([]uint64{uint64(i), uint64(j)})
					if err != nil {
						t.Fatal(err)
					}
					ok = ok && holds
					if name == "Ordered" && site.Operation == "%" && holds != (x == 0 || y != 0) {
						t.Fatalf("second operation reached after panic (%d,%d)", x, y)
					}
				}
				if ok != want {
					t.Fatalf("%s(%d,%d) safe=%t, native=%t", name, x, y, ok, want)
				}
				if (i < 2 || i == 255) && (j < 2 || j == 255) {
					_, err := core.Eval(prog, []core.Value{{Word: uint64(i)}, {Word: uint64(j)}})
					if (err == nil) != want || err != nil && !errors.Is(err, core.ErrDivideByZero) {
						t.Fatalf("%s(%d,%d) semantic result: %v", name, x, y, err)
					}
				}
			}
		}
	}
	order := byName["Ordered"]
	if len(order) != 2 || order[0].Operation != "/" || order[1].Operation != "%" {
		t.Fatal(order)
	}
	if len(byName["Wrapped"]) != 1 || len(byName["Reviewed"]) != 1 {
		t.Fatal("missing wrapped or reviewed obligation")
	}
	for i := range 256 {
		safe, err := byName["Wrapped"][0].Goal.Eval([]uint64{uint64(i)})
		if err != nil || safe != nativeSafe(func() { safety.Wrapped(uint8(i)) }) {
			t.Fatalf("wrapped %d: %v, %v", i, safe, err)
		}
	}
	goal := byName["Reviewed"][0].Goal
	if ok, err := goal.Eval([]uint64{1, 0}); err != nil || !ok || len(goal.Spec().Assumptions) != 1 {
		t.Fatalf("missing reviewed domain: %v,%v", ok, err)
	}
}

func TestSafetyRegeneration(t *testing.T) {
	p, err := Safety(t.Context(), ".", safetySelection)
	if err != nil {
		t.Fatal(err)
	}
	if err := p.Validate(t.Context(), ".", safetySelection); err != nil {
		t.Fatal(err)
	}
	for name, mutate := range map[string]func(*SafetyPlan){
		"omission": func(p *SafetyPlan) { p.Sites = p.Sites[1:] },
		"order":    func(p *SafetyPlan) { p.Sites[0], p.Sites[1] = p.Sites[1], p.Sites[0] },
		"location": func(p *SafetyPlan) { p.Sites[0].At.Line++ },
		"goal":     func(p *SafetyPlan) { p.Sites[0].Goal = nil },
	} {
		q := *p
		q.Sites = slices.Clone(p.Sites)
		mutate(&q)
		if err := q.Validate(t.Context(), ".", safetySelection); err == nil {
			t.Errorf("accepted %s", name)
		}
	}
}

func TestSafetyGaps(t *testing.T) {
	sel := mc.Selection{Patterns: []string{"./testdata/safety/blocked"}}
	p, err := Safety(t.Context(), ".", sel)
	if err != nil {
		t.Fatal(err)
	}
	if len(p.Gaps) != 4 || len(p.Sites) != 4 {
		t.Fatalf("sites=%+v gaps=%+v", p.Sites, p.Gaps)
	}
	if err := p.Validate(t.Context(), ".", sel); err == nil {
		t.Fatal("accepted incomplete plan")
	}
}
