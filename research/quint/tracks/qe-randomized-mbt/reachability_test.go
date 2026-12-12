package qe_test

import (
	"encoding/json"
	"os"
	"os/exec"
	"path/filepath"
	"slices"
	"strings"
	"testing"
	"time"

	"github.com/nickethier/vergo/research/quint/tracks/qe-randomized-mbt/mbt"
)

// TestReachability gates every declared `observation` in the randomized specs.
// A goal that is unreachable in the domain is reported as not observed, which
// is how an agent-authored spec is shown to be vacuous for that scenario.
func TestReachability(t *testing.T) {
	dir := t.TempDir()
	cases := []struct {
		spec, main, obs string
		want            bool
	}{
		{"specs/transfer.qnt", "transfer_bounded", "reserveSucceeded", true},
		{"specs/transfer.qnt", "transfer_bounded", "committedSomething", true},
		{"specs/transfer.qnt", "transfer_bounded", "rejectedForOverflow", false}, // small balances never near uint64 max
		{"specs/transfer.qnt", "transfer_edge", "rejectedForOverflow", true},
		{"specs/workqueue.qnt", "workqueue", "blockedSubmit", true},
		{"specs/workqueue.qnt", "workqueue", "canceledWhileBlocked", true},
		{"specs/workqueue.qnt", "workqueue", "duplicateRejected", true},
		{"specs/workqueue.qnt", "workqueue", "drainedClose", true},
		{"specs/workqueue.qnt", "workqueue", "closeWithQueued", true},
		{"specs/workqueue.qnt", "workqueue_guarded", "canceledWhileBlocked", true},
		{"specs/lease.qnt", "lease", "leaseExpired", true},
		{"specs/lease.qnt", "lease", "fencedWriteRejected", true},
		{"specs/lease.qnt", "lease", "reacquired", true},
		{"specs/lease.qnt", "lease", "staleWriteAfterNewer", true},
	}
	for _, c := range cases {
		start := time.Now()
		r, err := mbt.Reach(c.spec, c.main, c.obs, 1, 2000, 30, dir)
		if err != nil {
			t.Fatalf("%s/%s: %v", c.main, c.obs, err)
		}
		t.Logf("REACH %s %s observed=%t status=%q exit=%d (%s)", c.main, c.obs, r.Observed, r.Status, r.ExitCode, time.Since(start).Round(time.Millisecond))
		if r.Observed != c.want {
			t.Errorf("%s/%s: observed=%t, want %t", c.main, c.obs, r.Observed, c.want)
		}
	}
}

// TestWitnessesDeprecated records what Quint 0.35.0 prints for --witnesses and
// that an unreached witness does NOT fail the run (exit 0): fail-open.
func TestWitnessesDeprecated(t *testing.T) {
	out, code, err := mbt.WitnessesProbe("specs/lease.qnt", "lease", 1, 200, 20, "nextToken >= 99")
	if err != nil {
		t.Fatal(err)
	}
	t.Logf("WITNESSES exit=%d output:\n%s", code, out)
	if !strings.Contains(out, "--witnesses is deprecated") {
		t.Errorf("expected deprecation warning, got %q", out)
	}
	if code != 0 {
		t.Errorf("--witnesses with an unreachable expression exited %d; documented fail-open behavior is exit 0", code)
	}
	if !strings.Contains(out, "no trace reached nextToken >= 99") {
		t.Errorf("expected text-only unreached warning, got %q", out)
	}
}

// TestWitnessesOutJSONHasNoCounts documents that --out for --witnesses carries
// status "ok" and no per-witness data, and that --help flags the deprecation.
func TestWitnessesOutJSONHasNoCounts(t *testing.T) {
	out := filepath.Join(t.TempDir(), "w.json")
	cmd := exec.Command("quint", "run", "specs/lease.qnt", "--main=lease", "--backend=rust", "--seed=1",
		"--max-samples=200", "--max-steps=20", "--witnesses", "nextToken >= 2", "nextToken >= 99", "--out="+out)
	if b, err := cmd.CombinedOutput(); err != nil {
		t.Fatalf("%v\n%s", err, b)
	}
	raw, err := os.ReadFile(out)
	if err != nil {
		t.Fatal(err)
	}
	var doc map[string]json.RawMessage
	if err := json.Unmarshal(raw, &doc); err != nil {
		t.Fatal(err)
	}
	keys := make([]string, 0, len(doc))
	for k := range doc {
		keys = append(keys, k)
		if strings.Contains(strings.ToLower(k), "witness") {
			t.Errorf("unexpected witness data key %q", k)
		}
	}
	slices.Sort(keys)
	t.Logf("WITNESSES --out keys=%v status=%s (witness nextToken>=99 was never reached, run still succeeded)", keys, doc["status"])
	if string(doc["status"]) != `"ok"` {
		t.Errorf("status = %s", doc["status"])
	}

	help, err := exec.Command("quint", "run", "--help").CombinedOutput()
	if err != nil {
		t.Fatal(err)
	}
	flat := strings.Join(strings.Fields(string(help)), " ")
	if !strings.Contains(flat, "[deprecated: declare observation definitions, or use --observation]") {
		t.Errorf("--help no longer marks --witnesses deprecated: %s", flat)
	}
	t.Log("HELP --witnesses marked [deprecated: declare observation definitions, or use --observation]")
}
