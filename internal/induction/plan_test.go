package induction

import (
	"testing"

	"github.com/nickethier/vergo/internal/core"
)

func TestPlans(t *testing.T) {
	for _, inv := range []Invariant{SumSuffix, Membership} {
		for _, width := range []int{32, 64} {
			p := pattern("example.com/package", "RuleTest", "Helper", width, inv)
			fresh := func() Plan {
				x, e := Generate(p)
				if e != nil {
					t.Fatal(inv, e)
				}
				return x
			}
			plan := fresh()
			checks, err := Check(p, plan)
			if err != nil || len(checks) != 3 {
				t.Fatalf("%s: %v", inv, err)
			}
			for i := range plan.Steps {
				x := fresh()
				x.Steps = append(x.Steps[:i], x.Steps[i+1:]...)
				if _, err := Check(p, x); err == nil {
					t.Fatal("accepted missing", plan.Steps[i])
				}
			}
			for _, mutate := range []func(*Plan){
				func(x *Plan) { x.Source[0] ^= 1 },
				func(x *Plan) { x.Invariant = "true" },
				func(x *Plan) { x.Remaining.Length = x.Remaining.Counter },
				func(x *Plan) { x.Remaining.Counter++ },
				func(x *Plan) { x.Required[1] = x.Required[0] },
				func(x *Plan) { x.Required = x.Required[:1] },
			} {
				x := fresh()
				mutate(&x)
				if _, err := Check(p, x); err == nil {
					t.Fatal("accepted corrupted proof", x)
				}
			}
		}
	}
}

func TestAlteredLoop(t *testing.T) {
	// Rebind the source digest by generating from each changed program.
	// Semantic rejection must survive a fresh proposal.
	for _, mutate := range []func(*core.Program){
		func(q *core.Program) { q.Step.Cond.Op = "<=" },
		func(q *core.Program) { q.Step.Yes.Values[0].Op = "-" },
		func(q *core.Program) { q.Step.Yes.Values[1].Args[1].Value = "0" },
		func(q *core.Program) { q.Entry.Values[0].Value = "1" },
		func(q *core.Program) { q.Step.No.Values[0] = q.Entry.Values[0] },
		func(q *core.Program) { q.Writable = true },
		func(q *core.Program) { q.Inputs = append(q.Inputs, "[]uint64") },
		func(q *core.Program) { q.Step.Yes.Checks[0].Op = "store" },
	} {
		p := pattern("example.com/package", "RuleTest", "Helper", 64, SumSuffix)
		mutate(p.Callees[0])
		reject(t, p)
	}
	for _, mutate := range []func(*core.Program){
		func(p *core.Program) { p.Entry.Cond.Op = "!=" },
		func(p *core.Program) { p.Entry.No.Checks[0].Args[1].Value = "1" },
		func(p *core.Program) { p.Callees[0].Step.Yes.Yes.Values[0].Value = "false" },
		func(p *core.Program) { p.Callees[0].Step.Yes.Cond.Op = "!=" },
	} {
		p := pattern("example.com/package", "RuleTest", "Helper", 64, Membership)
		mutate(p)
		reject(t, p)
	}
}

func reject(t *testing.T, p *core.Program) {
	t.Helper()
	plan, err := Generate(p)
	if err == nil {
		if _, err := Check(p, plan); err == nil {
			t.Fatal("accepted changed program")
		}
	}
}
