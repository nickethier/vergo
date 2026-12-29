package progress_test

import (
	"context"
	"errors"
	"os"
	"os/exec"
	"testing"
	"time"

	"github.com/nickethier/vergo/pkg/itf"
	"github.com/nickethier/vergo/pkg/shared/quint"
)

func TestLeaseContention(t *testing.T) {
	runner, err := quint.Resolve()
	if err != nil {
		if errors.Is(err, exec.ErrNotFound) && os.Getenv("VERGO_REQUIRE_QUINT") != "1" && os.Getenv("VERGO_QUINT_BIN") == "" {
			t.Skip(err)
		}
		t.Fatal(err)
	}
	ctx, cancel := context.WithTimeout(t.Context(), 2*time.Minute)
	defer cancel()
	const spec = "contention.qnt"
	if err := runner.Typecheck(ctx, spec); err != nil {
		t.Fatal(err)
	}
	goals := []string{"waiting", "contended", "lastChance", "handedOff"}
	observations, err := runner.CheckObservations(ctx, spec, "rotation", goals, 20, 4, "42")
	if err != nil {
		t.Fatal(err)
	}
	for _, obs := range observations {
		if !obs.Reached {
			t.Fatalf("no witness for %s", obs.Name)
		}
	}
	sim := func(m string, depth int, status string) *quint.SimResult {
		t.Helper()
		r, err := runner.Simulate(ctx, quint.SimOpts{
			Spec: spec, Main: m, Invariant: "timely", Samples: 20, MaxSteps: depth, Seed: "42",
		})
		if err != nil {
			t.Fatal(err)
		}
		if r.Status != status {
			t.Fatalf("%s after %d steps: got %s, want %s", m, depth, r.Status, status)
		}
		return r
	}
	sim("rotation", 4, "simulated")
	// Granting to A first is legal. Expiry consumes no decision.
	sim("biased", 2, "simulated")
	r := sim("biased", 3, "refuted")
	if r.Failure == nil {
		t.Fatal("missing missed-deadline witness")
	}
	trace, err := itf.Parse(r.Failure.ITF)
	if err != nil {
		t.Fatal(err)
	}
	if len(trace.States) != 4 {
		t.Fatalf("expected init, grantA, expire, grantA; got %d states", len(trace.States))
	}
	for i, s := range trace.States {
		window, err := itf.Decode[struct {
			Limit, Remaining int
			Pending          bool
		}](s.Vars["window"])
		if err != nil || !window.Pending || window.Limit != 2 || window.Remaining != []int{2, 1, 1, 0}[i] || s.Vars["owner"] != []string{"", "a", "", "a"}[i] {
			t.Fatalf("state %d: %+v: %v", i, s.Vars, err)
		}
	}
}
