package condition

import (
	"slices"
	"strings"
	"testing"

	"github.com/nickethier/vergo/internal/logic"
	mc "github.com/nickethier/vergo/internal/modcontract"
)

func summaryPlan(t *testing.T, pattern string) *SummaryPlan {
	t.Helper()
	p, err := Summaries(t.Context(), ".", mc.Selection{Patterns: []string{pattern}})
	if err != nil {
		t.Fatal(err)
	}
	if p.Version != mc.SummaryVersion || len(p.Inventory.Gaps) != 0 {
		t.Fatalf("invalid summary v%d with gaps %v", p.Version, p.Inventory.Gaps)
	}
	closure, err := logic.NewClosure(p.Entries)
	if err != nil {
		t.Fatal(err)
	}
	for _, b := range p.Bridges {
		if b.Site.Callee != b.Callee.Target || len(b.Requirements) != 1 || b.Fact == nil || b.Label != "ensures.1" {
			t.Fatalf("incomplete bridge: %+v", b)
		}
		if claim, _ := closure.Lookup(b.Requirements[0].ID()); claim == nil {
			t.Fatalf("omitted site precondition for %+v", b.Site)
		}
	}
	return p
}

func evalSummary(t *testing.T, o *logic.Obligation, want bool, values ...uint64) {
	t.Helper()
	if got, err := o.Eval(values); err != nil || got != want {
		t.Fatalf("Eval(%v) = %v, %v, want %v", values, got, err, want)
	}
}

func TestSummaryQuota(t *testing.T) {
	p := summaryPlan(t, "../modcontract/testdata/quota")
	if len(p.Bridges) != 4 || len(p.Inventory.Sites) != 4 {
		t.Fatalf("%d bridges for %d sites", len(p.Bridges), len(p.Inventory.Sites))
	}
	var alloc [2]*mc.Bridge
	for i, b := range p.Bridges {
		if b.Site.Caller.Name == "Allocate" {
			alloc[b.Site.Ordinal] = &p.Bridges[i]
		}
	}
	first, second := alloc[0], alloc[1]
	if first == nil || second == nil || len(second.Arguments) != 2 {
		t.Fatal("missing Allocate bridge")
	}
	evalSummary(t, first.Fact, true, 10, 3, 8, 7)
	evalSummary(t, first.Fact, false, 10, 3, 8, 8)
	evalSummary(t, second.Arguments[1], true, 10, 3, 4, 7, 7)
	evalSummary(t, second.Arguments[1], false, 10, 3, 4, 7, 3)
	evalSummary(t, second.Fact, true, 10, 3, 4, 7, 3)
	evalSummary(t, second.Fact, false, 10, 3, 4, 7, 7)

	// The second site has its own inputs and one shared fresh result.
	// If the first guarantee were missing, remaining=8 would pass the
	// second guard even though used+requested exceeds the limit.
	req := second.Requirements[0]
	evalSummary(t, req, true, 10, 3, 8, 8)
	evalSummary(t, req, true, 10, 3, 8, 7)
	evalSummary(t, req, true, ^uint64(0), ^uint64(0)-1, 1, 1)
	fact := first.Fact.Spec()
	fact.Assumptions, fact.Dependencies = nil, nil
	id := mustNew(t, fact).ID()
	s := req.Spec()
	index := slices.IndexFunc(s.Assumptions, func(a uint32) bool {
		term := s
		term.Assumptions, term.Dependencies, term.Conclusion = nil, nil, a
		return mustNew(t, term).ID() == id
	})
	if index < 0 {
		t.Fatal("second requirement missing the first instantiated guarantee")
	}
	s.Assumptions = slices.Delete(s.Assumptions, index, index+1)
	evalSummary(t, mustNew(t, s), false, 10, 3, 8, 8)
}

const chainPattern = "./testdata/summary"

func TestSummaryChain(t *testing.T) {
	p := summaryPlan(t, chainPattern)
	if len(p.Bridges) != 3 || len(p.Inventory.Sites) != 3 {
		t.Fatalf("%d bridges for %d sites", len(p.Bridges), len(p.Inventory.Sites))
	}
	// Every audited prerequisite must precede its client, even when the
	// same leaf supplies a fact to more than one caller.
	if len(p.Sources) != 3 {
		t.Fatalf("got %d implementation sources", len(p.Sources))
	}
	for i, name := range []string{"Leaf", "Middle", "Upper"} {
		if !strings.HasSuffix(p.Sources[i].Program, "."+name) {
			t.Fatalf("implementation order: %+v", p.Sources)
		}
	}
	leafBody := false
	for _, e := range p.Entries {
		for _, n := range e.Claim.Spec().Nodes {
			if n.Op == logic.Sub {
				if !strings.HasSuffix(e.Origin.Program, ".Leaf") {
					t.Fatalf("unfolded leaf into %+v", e.Origin)
				}
				leafBody = true
			}
		}
	}
	if !leafBody {
		t.Fatal("missing leaf implementation control")
	}
	edges := map[string]bool{"Upper.Middle": true, "Upper.Leaf": true, "Middle.Leaf": true}
	for _, b := range p.Bridges {
		key := b.Site.Caller.Name + "." + b.Site.Callee.Name
		if !edges[key] {
			t.Fatalf("unexpected expansion %s", key)
		}
		delete(edges, key)
		if b.Site.Caller.Name == "Middle" {
			evalSummary(t, b.Fact, true, 255, 255)
			evalSummary(t, b.Fact, false, 255, 0)
			continue
		}
		// Deliberately supply a wrong return for both possible callees.
		// The untaken sibling must neither demand nor contribute a fact.
		for _, flag := range []uint64{0, 1} {
			taken := (flag == 1) == (b.Site.Callee.Name == "Middle")
			values := make([]uint64, len(b.Fact.Spec().Inputs))
			values[0], values[1] = flag, 255
			evalSummary(t, b.Fact, !taken, values...)
			values[len(values)-1] = 255
			evalSummary(t, b.Fact, true, values...)
		}
	}
}

func TestSummaryRegeneration(t *testing.T) {
	sel := mc.Selection{Patterns: []string{chainPattern}}
	p := summaryPlan(t, chainPattern)
	if err := p.Validate(t.Context(), ".", sel); err != nil {
		t.Fatal(err)
	}
	for name, mutate := range map[string]func(*SummaryPlan){
		"version":      func(q *SummaryPlan) { q.Version++ },
		"changed body": func(q *SummaryPlan) { q.Sources = slices.Clone(q.Sources); q.Sources[0].IR[0] ^= 1 },
		"callee":       func(q *SummaryPlan) { q.Bridges[0].Callee.Target = q.Bridges[0].Site.Caller },
		"postcondition": func(q *SummaryPlan) {
			// Replace a guarantee with its negation under exactly the same
			// context and signature, preserving a well-formed graph.
			s := q.Bridges[0].Fact.Spec()
			s.Nodes = append(s.Nodes, logic.Node{Op: logic.Not, Sort: logic.Bool, Args: []uint32{s.Conclusion}})
			s.Conclusion = uint32(len(s.Nodes) - 1)
			q.Bridges[0].Fact = mustNew(t, s)
		},
		"missing requirement": func(q *SummaryPlan) { q.Bridges[0].Requirements = nil },
		"missing entry":       func(q *SummaryPlan) { q.Entries = q.Entries[1:] },
		"swapped site":        func(q *SummaryPlan) { q.Bridges[0].Site, q.Bridges[1].Site = q.Bridges[1].Site, q.Bridges[0].Site },
	} {
		q := *p
		q.Bridges = slices.Clone(p.Bridges)
		mutate(&q)
		if err := q.Validate(t.Context(), ".", sel); err == nil {
			t.Errorf("accepted %s", name)
		}
	}
}
