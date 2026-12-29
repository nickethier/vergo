package abstract_test

import (
	"context"
	"os"
	"path/filepath"
	"strings"
	"testing"
	"time"

	"github.com/nickethier/vergo/pkg/itf"
	"github.com/nickethier/vergo/pkg/shared/quint"
)

type issuerSnapshot struct {
	Now, Epoch, Until, Pending, High int
	ProtectedUntil, HighWater        int
	BadDecision, Rejected            bool
}

// TestIssuerSchedules uses the same transition budget for safety, each
// independent observation and the two model mutants. Only a counterexample
// with the intended final transition counts as detection.
func TestIssuerSchedules(t *testing.T) {
	runner := issuerRunner(t)
	ctx, cancel := context.WithTimeout(t.Context(), 2*time.Minute)
	defer cancel()
	opts := issuerOptions(t)
	if err := runner.Typecheck(ctx, opts.Spec); err != nil {
		t.Fatal(err)
	}
	clean, err := runner.Simulate(ctx, opts)
	if err != nil {
		t.Fatal(err)
	}
	if clean.Status != "simulated" {
		t.Fatalf("clean issuer: %s", clean.Status)
	}
	goals := []string{"twoGrants", "staleRejected"}
	for _, goal := range goals {
		result, err := runner.CheckObservation(ctx, quint.ObservationOpts{
			Spec: opts.Spec, Main: opts.Main, Observation: goal,
			Samples: opts.Samples, MaxSteps: opts.MaxSteps, Seed: opts.Seed,
		})
		if err != nil {
			t.Fatal(err)
		}
		if !result.Reached {
			t.Fatalf("no witness for %s in %d steps", goal, opts.MaxSteps)
		}
	}

	dir := t.TempDir()
	lib, err := os.ReadFile("../../../../specs/fencing.qnt")
	if err != nil {
		t.Fatal(err)
	}
	if err := os.WriteFile(filepath.Join(dir, "fencing.qnt"), lib, 0600); err != nil {
		t.Fatal(err)
	}
	source, err := os.ReadFile(opts.Spec)
	if err != nil {
		t.Fatal(err)
	}
	replace := func(model, original, mutant string) string {
		t.Helper()
		if strings.Count(model, original) != 1 {
			t.Fatalf("expected a unique site for %q", original)
		}
		return strings.Replace(model, original, mutant, 1)
	}
	model := replace(string(source), "../../../../specs/fencing", "./fencing")
	check := func(mutant string, witness func(issuerSnapshot, issuerSnapshot) bool) {
		t.Helper()
		input := opts
		input.Spec = filepath.Join(dir, "issuer.qnt")
		if err := os.WriteFile(input.Spec, []byte(mutant), 0600); err != nil {
			t.Fatal(err)
		}
		result, err := runner.Simulate(ctx, input)
		if err != nil {
			t.Fatal(err)
		}
		if result.Status != "refuted" || result.Failure == nil {
			t.Fatalf("missing mutant refutation: %s", result.Status)
		}
		trace, err := itf.Parse(result.Failure.ITF)
		if err != nil {
			t.Fatal(err)
		}
		last := len(trace.States) - 1
		if last < 1 || last > opts.MaxSteps {
			t.Fatalf("invalid witness length %d", last)
		}
		snapshot := func(i int) issuerSnapshot {
			s, err := itf.Decode[issuerSnapshot](trace.States[i].Vars)
			if err != nil {
				t.Fatal(err)
			}
			return s
		}
		before, after := snapshot(last-1), snapshot(last)
		if before.BadDecision || !after.BadDecision || !witness(before, after) {
			t.Fatalf("unexpected counterexample at step %d: %+v -> %+v", last, before, after)
		}
	}
	check(replace(model, "now >= until", "now + 1 >= until"), func(before, after issuerSnapshot) bool {
		return before.Epoch > 0 && before.Now+1 == before.ProtectedUntil &&
			after.Now == before.Now && after.Epoch == before.Epoch+1
	})
	// Keep the fence monotonic to isolate the resource's incorrect decision.
	stale := replace(model, "lease::accepts(high, token)", "token > 0")
	stale = replace(stale, "if (accepted) token", "if (accepted and token > high) token")
	check(stale, func(before, after issuerSnapshot) bool {
		return before.Pending > 0 && before.Pending < before.HighWater &&
			after.Pending == 0 && after.High == before.HighWater && !after.Rejected
	})
}
