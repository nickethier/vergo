package main

import (
	"encoding/json"
	"os"
	"os/exec"
	"runtime"
	"strings"
	"testing"
	"time"

	"github.com/nickethier/vergo/internal/check"
	"github.com/nickethier/vergo/internal/proofbench"
)

type retryRecord struct {
	baselineRecord
	Revision         string        `json:"revision"`
	Trial            int           `json:"trial"`
	Budget           time.Duration `json:"budget_ns"`
	Procs            int           `json:"gomaxprocs"`
	UseExistingCache bool          `json:"use_existing_cache"`
	LibraryNS        int64         `json:"library_wait_ns"`
}

// A timeout is a measurement only for a positive case. A false control must
// have a counterexample, and infrastructure failures invalidate the run.
func (r retryRecord) valid() bool {
	if r.Expected == ruleBroken {
		return r.Status == ruleBroken
	}
	if r.Status == ruleProved {
		return true
	}
	return r.Status == ruleUnproved && (r.ReasonCode == "timeout" || r.ReasonCode == "step_limit" || r.ReasonCode == "no_automatic_proof")
}

// Run alone. A retry never replaces the default-budget observation.
func TestRetryBaseline(t *testing.T) {
	path := os.Getenv("VERGO_RETRY_OUT")
	if path == "" {
		t.Skip("set VERGO_RETRY_OUT to a new JSONL file")
	}
	if runtime.GOOS != "linux" {
		t.Fatal("requires Linux cache isolation")
	}
	version, _, err := leanIdentity()
	if err != nil {
		t.Fatal(err)
	}
	read := func(tool string, args ...string) string {
		t.Helper()
		b, err := exec.Command(tool, args...).Output()
		if err != nil {
			t.Fatal(err)
		}
		return strings.TrimSpace(string(b))
	}
	rev := read("git", "rev-parse", "HEAD")
	t.Setenv("GOCACHE", read("go", "env", "GOCACHE"))
	reuse := os.Getenv("VERGO_RETRY_WARM") == "1"
	if !reuse {
		t.Setenv("XDG_CACHE_HOME", t.TempDir())
	}
	out, err := os.OpenFile(path, os.O_CREATE|os.O_WRONLY|os.O_EXCL, 0600)
	if err != nil {
		t.Fatal(err)
	}
	defer out.Close()
	enc := json.NewEncoder(out)
	run := func(trial int, budget time.Duration, name, want string) {
		t.Helper()
		row := retryRecord{Revision: rev, Trial: trial, Budget: budget, Procs: runtime.GOMAXPROCS(0), UseExistingCache: reuse}
		row.Case = proofbench.Case{Name: name, Dir: "internal/proofbench/testdata/retry", Group: "retry", Expected: want}
		row.Go, row.Lean, row.Platform = runtime.Version(), version, runtime.GOOS+"/"+runtime.GOARCH
		row.Pass = "warm"
		if trial == 0 {
			row.Pass = "priming"
		}
		row.Before = baselineCacheFiles(t)
		if err := row.measureWithin(t, budget); err != nil {
			row.Status, row.Detail = "error", err.Error()
		}
		row.After = baselineCacheFiles(t)
		for _, s := range row.Modules {
			if s.Name == check.LibraryStep {
				row.LibraryNS += s.Elapsed
			}
		}
		if err := enc.Encode(row); err != nil {
			t.Fatal(err)
		}
		t.Log(trial, budget, row.Name, row.Status, time.Duration(row.Wall))
		if !row.valid() {
			t.Fatalf("%s: %s %s", row.Name, row.Status, row.Detail)
		}
	}
	for trial := 0; trial <= 2; trial++ {
		for _, budget := range []time.Duration{ruleTimeLimit, 2 * ruleTimeLimit} {
			if trial == 0 && budget != ruleTimeLimit {
				continue
			}
			for _, name := range []string{"RuleCollector", "RuleEncodedSize", "RuleHost"} {
				run(trial, budget, name, ruleProved)
				run(trial, budget, name+"False", ruleBroken)
			}
		}
	}
}
