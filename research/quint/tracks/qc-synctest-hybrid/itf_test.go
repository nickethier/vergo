package hybrid

import (
	"encoding/json"
	"os"
	"os/exec"
	"path/filepath"
	"strconv"
	"testing"
	"testing/synctest"
	"time"
)

// itfInt decodes the Rust backend's arbitrary-precision integer envelope.
// The bounded models in this track fit into a Go int.
type itfInt int

func (n *itfInt) UnmarshalJSON(data []byte) error {
	var v struct {
		Digits string `json:"#bigint"`
	}
	if err := json.Unmarshal(data, &v); err != nil {
		return err
	}
	i, err := strconv.Atoi(v.Digits)
	*n = itfInt(i)
	return err
}

type noInput struct{}

type frame[I any, S comparable] struct {
	Label string
	Input I
	Want  S
}

func generate[S comparable, I any](t *testing.T, spec, step string, steps int) []frame[I, S] {
	t.Helper()
	out := filepath.Join(t.TempDir(), "trace_{seq}.itf.json")
	cmd := exec.CommandContext(t.Context(), "quint", "run", spec,
		"--backend=rust", "--mbt", "--step="+step, "--seed=1", "--max-samples=1",
		"--n-threads=1", "--max-steps="+strconv.Itoa(steps), "--out-itf="+out, "--verbosity=1")
	start := time.Now()
	log, err := cmd.CombinedOutput()
	wall := time.Since(start)
	if err != nil {
		t.Fatalf("%s: %v\n%s", cmd, err, log)
	}
	t.Logf("Quint %s/%s wall=%s\n%s", spec, step, wall, log)
	files, err := filepath.Glob(filepath.Join(filepath.Dir(out), "trace_*.itf.json"))
	if err != nil || len(files) != 1 {
		t.Fatalf("expected one ITF trace, got %v (%v)", files, err)
	}
	data, err := os.ReadFile(files[0])
	if err != nil {
		t.Fatal(err)
	}
	var document struct {
		States []struct {
			Action string `json:"mbt::actionTaken"`
			Frame  frame[I, S]
		}
	}
	if err := json.Unmarshal(data, &document); err != nil {
		t.Fatal(err)
	}
	if len(document.States) != steps+1 {
		t.Fatalf("got %d ITF states, want %d", len(document.States), steps+1)
	}
	trace := make([]frame[I, S], 0, len(document.States))
	for i, state := range document.States {
		action := step
		if i == 0 {
			action = "init"
		}
		if state.Action != action || state.Frame.Label == "" || (state.Frame.Label == "init") != (i == 0) {
			t.Fatalf("step %d: invalid MBT action %q / frame label %q (want action %q)", i, state.Action, state.Frame.Label, action)
		}
		trace = append(trace, state.Frame)
	}
	return trace
}

type difference[S comparable] struct {
	Step      int
	Action    string
	Got, Want S
}

// Replay runs one external action then observes the bubble at quiescence.
// Continue after mismatches so a rejected retry can be traced through completion.
func replay[I any, S comparable](t *testing.T, trace []frame[I, S], apply func(string, I) error, snapshot func() S) []difference[S] {
	t.Helper()
	var diffs []difference[S]
	for i, f := range trace {
		if err := apply(f.Label, f.Input); err != nil {
			t.Fatalf("step %d: %v", i, err)
		}
		synctest.Wait()
		if got := snapshot(); got != f.Want {
			diffs = append(diffs, difference[S]{i, f.Label, got, f.Want})
		}
	}
	return diffs
}
