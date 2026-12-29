package progress_test

import (
	"bytes"
	"encoding/json"
	"os"
	"os/exec"
	"strings"
	"testing"

	"github.com/nickethier/vergo/pkg/shared/quint"
)

// Opt in separately. The TLC translator shares a fixed Apalache port with
// other integration tests in this repository.
func TestLeaseProgressTLC(t *testing.T) {
	cli := os.Getenv("VERGO_TLC_CLI")
	if cli == "" {
		t.Skip("set VERGO_TLC_CLI to an absolute vergo path to check the scheduler with TLC")
	}
	run := func(step, property string, exit int) quint.TemporalResult {
		t.Helper()
		cmd := exec.CommandContext(t.Context(), cli, "temporal", "-spec", "examples/distributed/fenced/progress/handoff.qnt",
			"-step", step, "-property", property, "--json")
		var stderr bytes.Buffer
		cmd.Stderr = &stderr
		raw, err := cmd.Output()
		if cmd.ProcessState == nil || cmd.ProcessState.ExitCode() != exit {
			t.Fatalf("%s: expected exit %d, got %v: %s", step, exit, err, stderr.String())
		}
		var out struct{ Result quint.TemporalResult }
		if err := json.Unmarshal(raw, &out); err != nil {
			t.Fatal(err)
		}
		r := out.Result
		want := `implies(weakFair(` + step + `, Tup(owner, bypassed)), eventually(eq(owner, "b")))`
		if r.Formula != want || r.DistinctStates != 5 || r.SpecSHA256 == "" {
			t.Fatalf("unexpected %s formula %s or state count %d", step, r.Formula, r.DistinctStates)
		}
		return r
	}
	control := run("step", "progress", 0)
	mutant := run("biased", "starved", 1)
	if control.Status != "no_violation" || mutant.Status != "refuted" || control.SpecSHA256 != mutant.SpecSHA256 {
		t.Fatalf("unexpected control/mutant pair: %s, %s", control.Status, mutant.Status)
	}
	if mutant.LoopTo != 2 || !strings.Contains(mutant.Witness, "State 2: <grantA") ||
		!strings.Contains(mutant.Witness, "State 3: <expire") || !strings.Contains(mutant.Witness, "Back to state 2: <grantA") {
		t.Fatalf("unexpected starvation loop: %s", mutant.Witness)
	}
	t.Log(mutant.Witness)
}
