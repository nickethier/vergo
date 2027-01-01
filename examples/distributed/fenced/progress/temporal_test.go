package progress_test

import (
	"errors"
	"os"
	"os/exec"
	"strings"
	"testing"

	"github.com/nickethier/vergo/pkg/shared/quint"
)

func TestLeaseProgress(t *testing.T) {
	runner, err := quint.Resolve()
	if err != nil {
		missing(t, err)
	}
	goint, err := quint.ResolveGoint()
	if err != nil {
		missing(t, err)
	}
	run := func(step, property string) quint.TemporalResult {
		t.Helper()
		r, err := goint.VerifyTemporal(t.Context(), runner, quint.TemporalOpts{Spec: "handoff.qnt", Step: step, Temporal: property})
		if err != nil {
			t.Fatal(err)
		}
		want := `implies(weakFair(` + step + `, Tup(owner, bypassed)), eventually(eq(owner, "b")))`
		if r.Formula != want || r.DistinctStates != 5 || r.SpecSHA256 == "" {
			t.Fatalf("unexpected %s formula %s or state count %d", step, r.Formula, r.DistinctStates)
		}
		return r
	}
	control := run("step", "progress")
	mutant := run("biased", "starved")
	if control.Status != "no_violation" || mutant.Status != "refuted" || control.SpecSHA256 != mutant.SpecSHA256 {
		t.Fatalf("unexpected control/mutant pair: %s, %s", control.Status, mutant.Status)
	}
	if mutant.LoopTo == nil || *mutant.LoopTo != 1 || !strings.Contains(mutant.Witness, "State 1\n  > grantA") ||
		!strings.Contains(mutant.Witness, "State 2\n  > expire") || !strings.Contains(mutant.Witness, "goes back to state 1, and so on forever\n  > grantA") {
		t.Fatalf("unexpected starvation loop: %s", mutant.Witness)
	}
	t.Log(mutant.Witness)
}

func missing(t *testing.T, err error) {
	t.Helper()
	if os.Getenv("VERGO_REQUIRE_QUINT") == "1" || !errors.Is(err, exec.ErrNotFound) {
		t.Fatal(err)
	}
	t.Skip(err)
}
