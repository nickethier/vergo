package main

import (
	"encoding/json"
	"fmt"
	"os"
	"os/exec"
	"path/filepath"
	"regexp"
	"runtime"
	"strings"
	"testing"
	"time"

	"github.com/nickethier/vergo/internal/check"
	"github.com/nickethier/vergo/internal/core"
	"github.com/nickethier/vergo/internal/proofbench"
	"github.com/nickethier/vergo/internal/try"
)

// Run alone in a fresh Linux test process. Each pass starts at the first
// corpus entry. Only the first pass starts with empty Vergo library caches.
// The second reuses both the disk cache and in-process libraries.
func TestProofBaseline(t *testing.T) {
	path := os.Getenv("VERGO_E1_OUT")
	if path == "" {
		t.Skip("opt in with VERGO_E1_OUT")
	}
	if runtime.GOOS != "linux" {
		t.Fatal("requires Linux cache isolation")
	}
	version, _, err := leanIdentity()
	if err != nil {
		t.Fatal(err)
	}
	cache, err := exec.Command("go", "env", "GOCACHE").Output()
	if err != nil {
		t.Fatal(err)
	}
	t.Setenv("GOCACHE", strings.TrimSpace(string(cache)))
	t.Setenv("XDG_CACHE_HOME", t.TempDir())
	out, err := os.OpenFile(path, os.O_WRONLY|os.O_CREATE|os.O_EXCL, 0600)
	if err != nil {
		t.Fatal(err)
	}
	defer out.Close()
	enc := json.NewEncoder(out)
	for _, pass := range []string{"cold", "warm"} {
		for _, tc := range proofbench.Cases() {
			row := baselineRecord{Case: tc, Pass: pass, Go: runtime.Version(), Lean: version, Platform: runtime.GOOS + "/" + runtime.GOARCH, Modules: []baselineStep{}}
			row.Before = baselineCacheFiles(t)
			if err := row.measure(t); err != nil {
				row.Status = "error"
				row.Detail = err.Error()
			}
			row.After = baselineCacheFiles(t)
			if err := enc.Encode(row); err != nil {
				t.Fatal(err)
			}
			t.Log(pass, tc.Name, row.Status, time.Duration(row.Wall))
			if row.Status != tc.Expected {
				t.Errorf("%s: want %s, got %s: %s", tc.Name, tc.Expected, row.Status, row.Detail)
			}
		}
	}
}

func baselineCacheFiles(t *testing.T) int {
	dir, err := check.CacheDir()
	if err != nil {
		t.Fatal(err)
	}
	files, err := os.ReadDir(dir)
	if err != nil && !os.IsNotExist(err) {
		t.Fatal(err)
	}
	return len(files)
}

type baselineStep struct {
	Name    string `json:"name"`
	Elapsed int64  `json:"elapsed_ns"`
}
type baselineRecord struct {
	proofbench.Case
	Pass        string         `json:"pass"`
	Go          string         `json:"go"`
	Lean        string         `json:"lean"`
	Platform    string         `json:"platform"`
	Status      string         `json:"status"`
	Detail      string         `json:"detail"`
	Before      int            `json:"cache_files_before"`
	After       int            `json:"cache_files_after"`
	Load        int64          `json:"load_ns"`
	Try         int64          `json:"try_ns"`
	Prove       int64          `json:"prove_ns"`
	Wall        int64          `json:"wall_ns"`
	Prelude     int64          `json:"prelude_ns"`
	Modules     []baselineStep `json:"modules"`
	ModelBytes  int            `json:"model_bytes"`
	ReasonCode  string         `json:"reason_code,omitempty"`
	ReasonStep  string         `json:"reason_step,omitempty"`
	Assumptions []string       `json:"assumptions,omitempty"`
}

// Measure one rule at a time, with no other rules prebuilding libraries.
// This follows verifyRules' try-first policy. A broken input can avoid Lean.
func (r *baselineRecord) measure(t *testing.T) error {
	return r.measureWithin(t, ruleTimeLimit)
}

func (r *baselineRecord) measureWithin(t *testing.T, limit time.Duration) error {
	dir, err := filepath.Abs(filepath.Join("../..", r.Dir))
	if err != nil {
		return err
	}
	filter := regexp.MustCompile("^" + regexp.QuoteMeta(r.Name) + "$")
	start := time.Now()
	found, constants, err := core.LoadRules(dir, filter, ".")
	loaded := time.Now()
	r.Load = loaded.Sub(start).Nanoseconds()
	r.Wall = r.Load
	if err != nil {
		return err
	}
	if len(found.Errors) > 0 || len(found.Rules) != 1 || found.Rules[0].Name != r.Name {
		return fmt.Errorf("load returned %d rules, issues %v", len(found.Rules), found.Errors)
	}
	rule := found.Rules[0]
	results, err := try.Run(t.Context(), dir, found.Rules, constants[rule.Tested], try.Options{Tries: 10000, Seed: 42, Budget: 5 * time.Second})
	tried := time.Now()
	r.Try = tried.Sub(loaded).Nanoseconds()
	r.Wall = tried.Sub(start).Nanoseconds()
	if err != nil {
		return err
	}
	if len(results) != 1 {
		return fmt.Errorf("got %d try results", len(results))
	}
	result := results[0]
	hung := result.Status == try.Broken && result.Failure.Hung
	if result.Status == try.Broken && !(hung && rule.Status == core.RuleReady) {
		r.Status = ruleBroken
		r.Detail = result.Call()
		return nil
	}
	var p provedRule
	last := tried
	// Intervals run from Step callback to next callback or return. Audit
	// includes the final rule inspection and cleanup. Repeated names matter.
	end := func(now time.Time) {
		elapsed := now.Sub(last).Nanoseconds()
		if n := len(r.Modules); n == 0 {
			r.Prelude = elapsed
		} else {
			r.Modules[n-1].Elapsed = elapsed
		}
		last = now
	}
	p.proveWithin(t.Context(), limit, rule, func(name string) {
		end(time.Now())
		r.Modules = append(r.Modules, baselineStep{Name: name})
	})
	done := time.Now()
	end(done)
	r.Prove = done.Sub(tried).Nanoseconds()
	r.Wall = done.Sub(start).Nanoseconds()
	r.Status = p.Status
	r.Assumptions = p.Assumptions
	if p.Reason != nil {
		r.ReasonCode, r.ReasonStep = p.Reason.Code, p.Reason.Step
		r.Detail = fmt.Sprintf("%+v", p.Reason)
	}
	if hung && p.Status != ruleProved {
		r.Status = ruleBroken
		r.Detail = result.Call()
	}
	// Re-render only the model body outside wall time. This is not total
	// project size, and excludes contracts, tactics and imported libraries.
	if rule.Status == core.RuleReady {
		model, _, err := renderInterfaces([]*core.Program{rule.Program}, "auto", false)
		if err == nil {
			r.ModelBytes = len(model)
		}
	}
	return nil
}

// BenchmarkProofSource times in-memory production source construction only.
// Keep it separate from the full workflow so no libraries are warmed there.
func BenchmarkProofSource(b *testing.B) {
	for _, tc := range proofbench.Cases() {
		b.Run(tc.Name, func(b *testing.B) {
			dir, err := filepath.Abs(filepath.Join("../..", tc.Dir))
			if err != nil {
				b.Fatal(err)
			}
			report, err := core.Rules(dir, regexp.MustCompile("^"+regexp.QuoteMeta(tc.Name)+"$"), ".")
			if err != nil || len(report.Errors) != 0 || len(report.Rules) != 1 || report.Rules[0].Program == nil {
				b.Fatalf("load %s: %v %v", tc.Name, err, report.Errors)
			}
			p := report.Rules[0].Program
			b.Run("model", func(b *testing.B) {
				for b.Loop() {
					if _, _, err := renderInterfaces([]*core.Program{p}, "auto", false); err != nil {
						b.Fatal(err)
					}
				}
			})
			model, ifaces, err := renderInterfaces([]*core.Program{p}, "auto", false)
			if err != nil {
				b.Fatal(err)
			}
			root := ifaces.Functions[0]
			b.Run("templates", func(b *testing.B) {
				for b.Loop() {
					contract, err := ruleContract(root, ruleRestrictions{}, clockReadings{}, p.JoinedTexts()...)
					if err != nil {
						b.Fatal(err)
					}
					quick := quickProof(model, contract.source)
					detailedProof(p, model, contract, root)
					if _, err := project(p.Bits, model, contract.source, quick, nil, false, agreementPaths(p)...); err != nil {
						b.Fatal(err)
					}
				}
			})
		})
	}
}
