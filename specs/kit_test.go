package specs_test

import (
	"context"
	"errors"
	"os"
	"os/exec"
	"testing"
	"time"

	"github.com/nickethier/vergo/pkg/shared/quint"
)

func kitRunner(t *testing.T) *quint.Runner {
	t.Helper()
	runner, err := quint.Resolve()
	if err != nil {
		if errors.Is(err, exec.ErrNotFound) && os.Getenv("VERGO_REQUIRE_QUINT") != "1" && os.Getenv("VERGO_QUINT_BIN") == "" {
			t.Skip(err)
		}
		t.Fatal(err)
	}
	return runner
}

func TestDistributedKit(t *testing.T) {
	runner := kitRunner(t)
	ctx, cancel := context.WithTimeout(t.Context(), 2*time.Minute)
	defer cancel()
	const spec = "kit.qnt"
	if err := runner.Typecheck(ctx, spec); err != nil {
		t.Fatal(err)
	}
	obs, err := runner.CheckObservation(ctx, quint.ObservationOpts{
		Spec: spec, Main: "kit", Observation: "reordered", Samples: 50, MaxSteps: 3, Seed: "42",
	})
	if err != nil {
		t.Fatal(err)
	}
	if !obs.Reached {
		t.Fatal("no trace consumed the duplicate before its original")
	}
	result, err := runner.Simulate(ctx, quint.SimOpts{
		Spec: spec, Main: "kit", Invariant: "safe", Samples: 50, MaxSteps: 3, Seed: "42",
	})
	if err != nil {
		t.Fatal(err)
	}
	if result.Status != "simulated" {
		t.Fatalf("kit checks failed: %+v", result)
	}
}
