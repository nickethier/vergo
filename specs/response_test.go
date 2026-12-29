package specs_test

import (
	"context"
	"testing"
	"time"

	"github.com/nickethier/vergo/internal/itf"
	"github.com/nickethier/vergo/internal/quint"
)

func TestBoundedResponse(t *testing.T) {
	runner := kitRunner(t)
	ctx, cancel := context.WithTimeout(t.Context(), 2*time.Minute)
	defer cancel()
	const spec = "service.qnt"
	if err := runner.Typecheck(ctx, spec); err != nil {
		t.Fatal(err)
	}
	goals := []string{"triggered", "recoveredPending", "completedAfterRecovery"}
	results, err := runner.CheckObservations(ctx, spec, "service", goals, 100, 7, "42")
	if err != nil {
		t.Fatal(err)
	}
	for _, obs := range results {
		if !obs.Reached {
			t.Fatalf("no witness for %s", obs.Name)
		}
	}
	simulate := func(main, invariant string, steps int, want string) *quint.SimResult {
		t.Helper()
		r, err := runner.Simulate(ctx, quint.SimOpts{
			Spec: spec, Main: main, Invariant: invariant, Samples: 100, MaxSteps: steps, Seed: "42",
		})
		if err != nil {
			t.Fatal(err)
		}
		if r.Status != want {
			t.Fatalf("%s.%s after %d steps: %s, want %s", main, invariant, steps, r.Status, want)
		}
		return r
	}
	simulate("service", "timely", 7, "simulated")
	simulate("starved", "atMostOnce", 7, "simulated")
	// Submit consumes no decision. One deferral is legal and two must fail.
	simulate("starved", "timely", 2, "simulated")
	r := simulate("starved", "timely", 3, "refuted")
	if r.Failure == nil {
		t.Fatal("missing starvation counterexample")
	}
	tr, err := itf.Parse(r.Failure.ITF)
	if err != nil {
		t.Fatal(err)
	}
	if len(tr.States) != 4 {
		t.Fatalf("expected submit and two deferrals, got %d states", len(tr.States))
	}
	for i, s := range tr.States[1:] {
		w, err := itf.Decode[struct {
			Limit, Remaining int
			Pending          bool
		}](s.Vars["window"])
		if err != nil || w.Limit != 2 || w.Remaining != 2-i || !w.Pending {
			t.Fatalf("state %d window %+v: %v", i+1, w, err)
		}
	}
}
