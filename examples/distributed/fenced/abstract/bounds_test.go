package abstract_test

import (
	"context"
	"errors"
	"os"
	"os/exec"
	"path/filepath"
	"slices"
	"testing"
	"time"

	"github.com/nickethier/vergo/internal/manifest"
	"github.com/nickethier/vergo/pkg/itf"
	"github.com/nickethier/vergo/pkg/shared/quint"
)

func issuerRunner(t *testing.T) *quint.Runner {
	t.Helper()
	r, err := quint.Resolve()
	if err != nil {
		if errors.Is(err, exec.ErrNotFound) && os.Getenv("VERGO_REQUIRE_QUINT") != "1" && os.Getenv("VERGO_QUINT_BIN") == "" {
			t.Skip(err)
		}
		t.Fatal(err)
	}
	return r
}

// boundedCheckers returns both engines for bounded checks. They share no code
// but the model, so each test expects the same answer of them.
func boundedCheckers(t *testing.T, r *quint.Runner) map[string]quint.BoundedChecker {
	t.Helper()
	checkers := map[string]quint.BoundedChecker{}
	g, err := quint.ResolveGoint()
	switch {
	case err == nil:
		checkers[quint.BackendGoint] = g
	case !errors.Is(err, exec.ErrNotFound) || os.Getenv("VERGO_REQUIRE_QUINT") == "1":
		t.Fatal(err)
	}
	java := "java"
	if r.JavaHome != "" {
		java = filepath.Join(r.JavaHome, "bin", "java")
	}
	if quint.JavaMajor(t.Context(), java, 5*time.Second) >= 21 {
		checkers[quint.BackendApalache] = r
	}
	if len(checkers) == 0 {
		t.Skip("neither goint nor Java 21 is here")
	}
	return checkers
}

// Keep the receipt, simulation, negative controls and bounded witnesses
// on one transition system with one depth. No Go test implements this model.
func issuerOptions(t *testing.T) quint.SimOpts {
	t.Helper()
	f, err := manifest.Load("../../../..")
	if err != nil {
		t.Fatal(err)
	}
	for _, target := range f.Targets {
		if target.Name != "fenced-issuer" {
			continue
		}
		if target.Engine != "quint" || target.Spec != "examples/distributed/fenced/abstract/issuer.qnt" ||
			target.Mode != "both" || target.Module != "issuer" || target.Invariant != "safe" ||
			target.MaxSteps != 9 || target.BMCMaxSteps != 0 || target.Samples != 1000 || target.Seed != "42" ||
			!slices.Equal(target.Observations, []string{"twoGrants", "staleRejected"}) ||
			!slices.Equal(target.BMCObservations, target.Observations) {
			t.Fatalf("unexpected fenced-issuer contract: %+v", target)
		}
		return quint.SimOpts{Spec: "issuer.qnt", Main: target.Module, Invariant: target.Invariant, Samples: target.Samples, MaxSteps: target.MaxSteps, Seed: target.Seed}
	}
	t.Fatal("missing fenced-issuer target")
	return quint.SimOpts{}
}

// The manifest requires safety and both witnesses through step nine.
// Also check each goal just below and at its first reachable depth.
func TestIssuerBMC(t *testing.T) {
	r := issuerRunner(t)
	opts := issuerOptions(t)
	ctx, cancel := context.WithTimeout(t.Context(), 5*time.Minute)
	defer cancel()
	digest, _, err := quint.SpecClosureSHA256(opts.Spec)
	if err != nil {
		t.Fatal(err)
	}
	for engine, r := range boundedCheckers(t, r) {
		t.Run(engine, func(t *testing.T) {
			safety, err := r.VerifyBMC(ctx, quint.BMCOpts{Spec: opts.Spec, Main: opts.Main, Invariant: opts.Invariant, MaxSteps: opts.MaxSteps, RequireSelectors: true})
			if err != nil {
				t.Fatal(err)
			}
			if safety.Status != "checked_bounded" || safety.Failure != nil {
				t.Fatalf("safety: %s", safety.Status)
			}
			for _, goal := range []struct {
				name  string
				first int
			}{
				{"twoGrants", 4},
				{"staleRejected", 7},
			} {
				t.Run(goal.name, func(t *testing.T) {
					for _, depth := range []int{goal.first - 1, goal.first} {
						result, err := r.CheckBMCObservation(ctx, quint.BMCOpts{Spec: opts.Spec, Main: opts.Main, MaxSteps: depth}, goal.name)
						if err != nil {
							t.Fatal(err)
						}
						if depth < goal.first {
							if result.Reached || len(result.ITF) != 0 {
								t.Fatalf("unexpected witness at depth %d", depth)
							}
							continue
						}
						if !result.Reached || result.Step != depth {
							t.Fatalf("expected witness at step %d, reached=%t step=%d", depth, result.Reached, result.Step)
						}
						checkIssuerWitness(t, goal.name, depth, result.ITF)
					}
				})
			}
		})
	}
	if after, _, err := quint.SpecClosureSHA256(opts.Spec); err != nil || digest != after {
		t.Fatalf("issuer model changed during BMC: %v", err)
	}
}

func checkIssuerWitness(t *testing.T, name string, depth int, data []byte) {
	t.Helper()
	tr, err := itf.Parse(data)
	if err != nil {
		t.Fatal(err)
	}
	if len(tr.States) != depth+1 {
		t.Fatalf("expected %d transitions, got %d states", depth, len(tr.States))
	}
	var prev issuerSnapshot
	for i, state := range tr.States {
		s, err := itf.Decode[issuerSnapshot](state.Vars)
		if err != nil {
			t.Fatal(err)
		}
		if i == 0 && s != (issuerSnapshot{}) || s.BadDecision || s.High != s.HighWater || s.Until != s.ProtectedUntil {
			t.Fatalf("inconsistent state %d: %+v", i, s)
		}
		if i == depth {
			if name == "twoGrants" {
				if prev.Epoch != 1 || s.Epoch != 2 || prev.Now < prev.Until || s.Until != prev.Now+2 {
					t.Fatalf("expected second grant: %+v -> %+v", prev, s)
				}
			} else if prev.Epoch < 2 || prev.Pending <= 0 || prev.Pending >= prev.High || prev.Rejected || !s.Rejected || s.Pending != 0 || s.High != prev.High {
				t.Fatalf("expected stale delivery with fence preserved: %+v -> %+v", prev, s)
			}
		}
		prev = s
	}
}
