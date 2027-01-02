package progress_test

import (
	"strings"
	"testing"

	"github.com/nickethier/vergo/pkg/shared/quint"
)

func TestLeaseProgress(t *testing.T) {
	run := func(step, property string) quint.TemporalResult {
		t.Helper()
		r, err := quint.Goint{}.VerifyTemporal(t.Context(), quint.TemporalOpts{Spec: "handoff.qnt", Step: step, Temporal: property})
		if err != nil {
			t.Fatal(err)
		}
		if !strings.Contains(r.Formula, "weakFair("+step+", (owner, bypassed))") || !strings.Contains(r.Formula, `eventually(owner == "b")`) || r.DistinctStates != 5 || r.SpecSHA256 == "" {
			t.Fatalf("unexpected %s formula %s or state count %d", step, r.Formula, r.DistinctStates)
		}
		return r
	}
	control := run("step", "progress")
	mutant := run("biased", "starved")
	if control.Status != "no_violation" || mutant.Status != "refuted" || control.SpecSHA256 != mutant.SpecSHA256 {
		t.Fatalf("unexpected control/mutant pair: %s, %s", control.Status, mutant.Status)
	}
	if mutant.LoopTo == nil || *mutant.LoopTo != 1 || !strings.Contains(mutant.Witness, "State 1, after grantA") ||
		!strings.Contains(mutant.Witness, "State 2, after expire") || !strings.Contains(mutant.Witness, "goes back to state 1, and repeats this forever") {
		t.Fatalf("unexpected starvation loop: %s", mutant.Witness)
	}
	t.Log(mutant.Witness)
}
