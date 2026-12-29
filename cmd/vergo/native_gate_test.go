package main

import (
	"bytes"
	"encoding/json"
	"fmt"
	"os"
	"os/exec"
	"path/filepath"
	"reflect"
	"runtime"
	"slices"
	"testing"
	"time"

	"github.com/nickethier/vergo/internal/conform"
	"github.com/nickethier/vergo/internal/core"
)

// Build a test-only CLI. Perturb the comparison for both Lean renderings so
// their agreement still checks. Restore the original IR before native execution.
// The mutant is fingerprinted normally, including during strict replay.
func takeCLI(t *testing.T, mutate bool) string {
	t.Helper()
	dir := t.TempDir()
	bin := filepath.Join(dir, "vergo")
	args := []string{"build", "-buildvcs=false", "-o", bin}
	if mutate {
		path, err := filepath.Abs("../../internal/conform/lean.go")
		if err != nil {
			t.Fatal(err)
		}
		source, err := os.ReadFile(path)
		if err != nil {
			t.Fatal(err)
		}
		render := []byte(`model, abi, err := core.RenderWithInterface(p, "auto")`)
		if bytes.Count(source, render) != 1 {
			t.Fatal("expected a unique model rendering site")
		}
		mutant := bytes.Replace(source, render, []byte(`
		if p.Function != "Quota.Take" || p.Entry == nil || p.Entry.Cond == nil || p.Entry.Cond.Op != ">" {
			return nil, "", fmt.Errorf("missing Take equality challenge")
		}
		p.Entry.Cond.Op = ">="
		model, abi, err := core.RenderWithInterface(p, "auto")
		p.Entry.Cond.Op = ">"
		`), 1)
		replacement := filepath.Join(dir, "lean.go")
		if err := os.WriteFile(replacement, mutant, 0600); err != nil {
			t.Fatal(err)
		}
		overlay, err := json.Marshal(map[string]map[string]string{"Replace": {path: replacement}})
		if err != nil {
			t.Fatal(err)
		}
		name := filepath.Join(dir, "overlay.json")
		if err := os.WriteFile(name, overlay, 0600); err != nil {
			t.Fatal(err)
		}
		args = append(args, "-overlay", name)
	}
	start := time.Now()
	cmd := exec.CommandContext(t.Context(), "go", append(args, ".")...)
	cmd.Env = append(os.Environ(), "GOWORK=") // the command needs the library in pkg
	if out, err := cmd.CombinedOutput(); err != nil {
		t.Fatalf("build: %v\n%s", err, out)
	}
	t.Logf("CLI build (mutant=%t): %s", mutate, time.Since(start))
	return bin
}

func runGateCLI(t *testing.T, dir, bin string, wantExit int, dst any, args ...string) {
	t.Helper()
	cmd := exec.CommandContext(t.Context(), bin, append(args, "--json")...)
	cmd.Dir = dir
	var stderr bytes.Buffer
	cmd.Stderr = &stderr
	start := time.Now()
	out, err := cmd.Output()
	t.Logf("%s wall time: %s", args[0], time.Since(start))
	if cmd.ProcessState == nil || cmd.ProcessState.ExitCode() != wantExit {
		t.Fatalf("%v expected exit %d, got %v\n%s\n%s", args, wantExit, err, out, stderr.Bytes())
	}
	if err := json.Unmarshal(out, dst); err != nil {
		t.Fatalf("%v: %v\n%s", args, err, out)
	}
}

func checkTakeGate(r sampleReport, platform string, mutant bool) error {
	if r.Platform != platform || r.Target != "take" || r.Error != "" ||
		r.Requested != 3 || r.Attempts != 3 || r.Compared != 3 || r.Rejected != 0 || r.Exhausted != 0 ||
		r.Domain == nil || r.Domain.Truncated || r.Domain.Size != "3" {
		return fmt.Errorf("incomplete %s corpus: %+v", platform, r)
	}
	if !mutant {
		if r.Status != "passed" || r.Mismatched != 0 || r.First != nil || r.Artifact != "" {
			return fmt.Errorf("unexpected baseline disagreement: %+v", r)
		}
		return nil
	}
	x := r.First
	if r.Status != "diverged" || r.Mismatched != 1 || r.Path != "result[0].Remaining" || r.Artifact == "" || x == nil ||
		!slices.Equal(x.Case.Inputs, []string{"70", "70"}) || x.Lean.Status != core.Returned || x.Go.Status != core.Returned ||
		!slices.Equal(x.Lean.Results, []string{"70", "false"}) || !slices.Equal(x.Go.Results, []string{"0", "true"}) {
		return fmt.Errorf("missing Take equality witness: %+v, first=%+v", r, x)
	}
	return nil
}

func TestNativeConformanceGate(t *testing.T) {
	if os.Getenv("GITHUB_JOB") != "core" {
		requireLeanForVerify(t)
		if runtime.GOOS != "linux" || runtime.GOARCH != "amd64" {
			t.Skip("Linux amd64 gate also runs linux/386")
		}
	}
	t.Setenv("GOWORK", "off")
	dir := t.TempDir()
	if err := os.CopyFS(dir, os.DirFS("../../testdata/module")); err != nil {
		t.Fatal(err)
	}
	if err := os.RemoveAll(filepath.Join(dir, ".vergo")); err != nil {
		t.Fatal(err)
	}
	for name, content := range map[string]string{
		"vergo.yaml": `version: 1
platforms: [linux/amd64, linux/386]
targets:
  - name: take
    package: .
    func: Quota.Take
    contract: verify/Take.lean
    proof: verify/TakeProof.lean
`,
		"domain.json": `{"bounds":{"input[0].Remaining":{"min":"70","max":"70"},"input[1]":{"min":"69","max":"71"}}}`,
	} {
		if err := os.WriteFile(filepath.Join(dir, name), []byte(content), 0600); err != nil {
			t.Fatal(err)
		}
	}
	// Explicit inventory, independent of manifest discovery and generation.
	runBatch := func(bin string, exit int) []sampleReport {
		t.Helper()
		var batch struct{ Result []sampleReport }
		runGateCLI(t, dir, bin, exit, &batch, "conform", "-target", "take", "-samples", "3", "-domain", "domain.json")
		if len(batch.Result) != 2 {
			t.Fatalf("expected both widths: %+v", batch)
		}
		return batch.Result
	}
	clean := runBatch(takeCLI(t, false), 0)
	bin := takeCLI(t, true)
	mutant := runBatch(bin, 1)
	var replayed []string
	for i, r := range mutant {
		platform := r.Platform
		if err := checkTakeGate(clean[i], platform, false); err != nil {
			t.Fatal(err)
		}
		if err := checkTakeGate(r, platform, true); err != nil {
			t.Fatal(err)
		}
		before := clean[i].Evidence
		if r.Evidence.Model == before.Model || r.Evidence.Build != before.Build || r.Evidence.Contract != before.Contract {
			t.Fatalf("expected only model drift on %s", platform)
		}
		var replay struct{ Result replayReport }
		runGateCLI(t, dir, bin, 1, &replay, "replay", r.Artifact)
		got := replay.Result
		want := r.Comparison
		want.Compared = 1
		if got.Platform != platform || got.Status != "diverged" || got.Saved != r.Evidence || len(got.Drift) != 0 || got.Reproduced != 1 ||
			!reflect.DeepEqual(got.Recorded, want) || !reflect.DeepEqual(got.Historical, want) || !reflect.DeepEqual(got.Current, want) {
			t.Fatalf("fresh replay failed for %s: %+v", platform, got)
		}
		replayed = append(replayed, got.Platform)
	}
	if !takeInventoryComplete(replayed) {
		t.Fatalf("expected one successful equality replay per width, got %v", replayed)
	}
}

// Maintain the required challenges independently of the executed batches.
func takeInventoryComplete(replayed []string) bool {
	return slices.Equal(replayed, []string{"linux/amd64", "linux/386"})
}

func TestNativeGateRejectsMaskedFailures(t *testing.T) {
	for _, bad := range [][]string{nil, {"linux/amd64"}, {"linux/386", "linux/386"}} {
		if takeInventoryComplete(bad) {
			t.Errorf("accepted replay inventory %v", bad)
		}
	}
	const platform = "linux/386"
	report := sampleReport{
		Target: "take", Platform: platform, Status: "diverged", Artifact: "failure.json",
		Requested: 3, Attempts: 3, Domain: &conform.DomainReport{Size: "3"},
		Comparison: conform.Comparison{Compared: 3, Mismatched: 1, Path: "result[0].Remaining", First: &conform.Record{
			Case: conform.Case{Inputs: []string{"70", "70"}},
			Lean: conform.Observation{Status: core.Returned, Results: []string{"70", "false"}},
			Go:   conform.Observation{Status: core.Returned, Results: []string{"0", "true"}},
		}},
	}
	if err := checkTakeGate(report, platform, true); err != nil {
		t.Fatal(err)
	}
	for name, change := range map[string]func(*sampleReport){
		"no comparisons":    func(r *sampleReport) { r.Compared = 0 },
		"missing challenge": func(r *sampleReport) { r.Mismatched = 0 },
		"missing witness":   func(r *sampleReport) { r.First = nil },
		"wrong width":       func(r *sampleReport) { r.Platform = "linux/amd64" },
		"missing runner":    func(r *sampleReport) { r.Error = "runner unavailable" },
		"missing artifact":  func(r *sampleReport) { r.Artifact = "" },
		"partial run":       func(r *sampleReport) { r.Status = "incomplete" },
	} {
		r := report
		change(&r)
		if checkTakeGate(r, platform, true) == nil {
			t.Errorf("accepted %s", name)
		}
	}
}
