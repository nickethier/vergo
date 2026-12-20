package abstract_test

import (
	"context"
	"errors"
	"os"
	"os/exec"
	"slices"
	"testing"
	"time"

	"github.com/nickethier/vergo/internal/manifest"
	"github.com/nickethier/vergo/internal/quint"
	"github.com/nickethier/vergo/pkg/itf"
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

// Keep the receipt, simulation, negative controls and symbolic witnesses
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
			!slices.Equal(target.Observations, []string{"twoGrants", "staleRejected"}) {
			t.Fatalf("unexpected fenced-issuer contract: %+v", target)
		}
		return quint.SimOpts{Spec: "issuer.qnt", Main: target.Module, Invariant: target.Invariant, Samples: target.Samples, MaxSteps: target.MaxSteps, Seed: target.Seed}
	}
	t.Fatal("missing fenced-issuer target")
	return quint.SimOpts{}
}

// TestIssuerBMC checks safety, then refutes the negation of each goal.
// An exit code alone cannot establish that the intended event occurred.
func TestIssuerBMC(t *testing.T) {
	r := issuerRunner(t)
	opts := issuerOptions(t)
	ctx, cancel := context.WithTimeout(t.Context(), 5*time.Minute)
	defer cancel()
	digest, _, err := quint.SpecClosureSHA256(opts.Spec)
	if err != nil {
		t.Fatal(err)
	}
	for _, inv := range []string{opts.Invariant, "noTwoGrants", "noStaleRejection"} {
		result, err := r.VerifyBMC(ctx, quint.BMCOpts{Spec: opts.Spec, Main: opts.Main, Invariant: inv, MaxSteps: opts.MaxSteps})
		if err != nil {
			t.Fatal(err)
		}
		if inv == opts.Invariant {
			if result.Status != "checked_bounded" || result.Failure != nil {
				t.Fatalf("safety: %s", result.Status)
			}
			continue
		}
		if result.Status != "refuted" || result.Failure == nil {
			t.Fatalf("%s: missing refutation (%s)", inv, result.Status)
		}
		tr, err := itf.Parse(result.Failure.ITF)
		if err != nil {
			t.Fatal(err)
		}
		last := len(tr.States) - 1
		if last < 1 || last > opts.MaxSteps {
			t.Fatalf("%s: invalid witness depth %d", inv, last)
		}
		var prev issuerSnapshot
		for i, state := range tr.States {
			s, err := itf.Decode[issuerSnapshot](state.Vars)
			if err != nil {
				t.Fatal(err)
			}
			if i == 0 && s != (issuerSnapshot{}) || s.BadDecision || s.High != s.HighWater || s.Until != s.ProtectedUntil {
				t.Fatalf("%s: inconsistent state %d: %+v", inv, i, s)
			}
			if i == last {
				if inv == "noTwoGrants" {
					if prev.Epoch != 1 || s.Epoch != 2 || prev.Now < prev.Until || s.Until != prev.Now+2 {
						t.Fatalf("expected second grant: %+v -> %+v", prev, s)
					}
				} else if prev.Epoch < 2 || prev.Pending <= 0 || prev.Pending >= prev.High || prev.Rejected || !s.Rejected || s.Pending != 0 || s.High != prev.High {
					t.Fatalf("expected stale delivery with fence preserved: %+v -> %+v", prev, s)
				}
			}
			prev = s
		}
		t.Logf("%s refuted at step %d of %d", inv, last, opts.MaxSteps)
	}
	if after, _, err := quint.SpecClosureSHA256(opts.Spec); err != nil || digest != after {
		t.Fatalf("issuer model changed during BMC: %v", err)
	}
}
