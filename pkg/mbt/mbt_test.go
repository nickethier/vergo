package mbt_test

import (
	"bytes"
	"context"
	"errors"
	"os"
	"os/exec"
	"path/filepath"
	"reflect"
	"strings"
	"testing"
	"time"

	"github.com/nickethier/vergo/pkg/internal/conformance"
	"github.com/nickethier/vergo/pkg/itf"
	"github.com/nickethier/vergo/pkg/mbt"
)

const traceJSON = `{"vars":["x","hidden"],"states":[{"x":{"#bigint":"0"},"hidden":true},{"x":{"#bigint":"2"},"hidden":true,"mbt::actionTaken":"add","mbt::nondetPicks":{"amount":{"#bigint":"2"}}}]}`

type driver struct {
	reset    func() error
	step     func(string, itf.Picks) error
	snapshot func() (map[string]int, error)
	close    func() error
}

func (d driver) Reset(context.Context) error {
	if d.reset != nil {
		return d.reset()
	}
	return nil
}
func (d driver) Step(_ context.Context, action string, picks itf.Picks) error {
	return d.step(action, picks)
}
func (d driver) Snapshot(context.Context) (map[string]int, error) { return d.snapshot() }
func (d driver) Close() error {
	if d.close != nil {
		return d.close()
	}
	return nil
}

func config(d driver) mbt.Config[map[string]int] {
	return mbt.Config[map[string]int]{Observe: []string{"x"}, NewDriver: func() mbt.Driver[map[string]int] { return d }}
}

func parseTrace(t *testing.T, data string) *itf.Trace {
	t.Helper()
	tr, err := itf.Parse([]byte(data))
	if err != nil {
		t.Fatal(err)
	}
	return tr
}

func writeFile(t *testing.T, dir, name, data string) string {
	t.Helper()
	path := filepath.Join(dir, name)
	if err := os.WriteFile(path, []byte(data), 0o600); err != nil {
		t.Fatal(err)
	}
	return path
}

func counter() driver {
	var x int
	return driver{
		reset:    func() error { x = 0; return nil },
		step:     func(_ string, p itf.Picks) error { r := p.Reader(); x += r.Int("amount"); return r.Err() },
		snapshot: func() (map[string]int, error) { return map[string]int{"x": x}, nil },
	}
}

func TestReplayVirtualTime(t *testing.T) {
	var x int
	var elapsed time.Duration
	d := driver{
		reset: func() error {
			go func() { x = 1 }()
			return nil
		},
		step: func(string, itf.Picks) error {
			start := time.Now()
			time.Sleep(time.Hour)
			elapsed = time.Since(start)
			go func() { x++ }()
			return nil
		},
		snapshot: func() (map[string]int, error) { return map[string]int{"x": x}, nil },
	}
	start := time.Now()
	tr := parseTrace(t, strings.Replace(traceJSON, `"#bigint":"0"`, `"#bigint":"1"`, 1))
	got := mbt.ReplayTrace(t, "virtual", "", 0, tr, config(d))
	if !got.OK() || got.Steps != 1 || elapsed != time.Hour || time.Since(start) > time.Second {
		t.Fatalf("replay = %+v, virtual time %v, wall time %v", got, elapsed, time.Since(start))
	}
}

func TestReplaySeparatesDriverFailuresAndMismatches(t *testing.T) {
	tr := parseTrace(t, traceJSON)
	stepErr := errors.New("step failed")
	for _, tc := range []struct {
		name, phase, msg string
		step             func(string, itf.Picks) error
	}{
		{"mismatch", "", "", func(string, itf.Picks) error { return nil }},
		{"panic", "panic", "unexpected panic", func(string, itf.Picks) error { panic("unexpected panic") }},
		{"missing pick", "step", "absent", func(_ string, p itf.Picks) error { r := p.Reader(); r.Int("absent"); return r.Err() }},
		{"step error", "step", "step failed", func(string, itf.Picks) error { return stepErr }},
	} {
		t.Run(tc.name, func(t *testing.T) {
			var stop chan struct{}
			var stopped bool
			d := driver{
				reset: func() error {
					stop = make(chan struct{})
					go func() { <-stop; stopped = true }()
					return nil
				},
				step:     tc.step,
				snapshot: func() (map[string]int, error) { return map[string]int{"x": 0}, nil },
				close:    func() error { close(stop); return nil },
			}
			got := mbt.ReplayTrace(t, tc.name, "", 3, tr, config(d))
			if got.OK() || !stopped || got.Steps != 1 {
				t.Fatalf("replay = %+v, worker stopped = %v", got, stopped)
			}
			if tc.phase == "" {
				want := []itf.FieldDiff{{Path: "x", Kind: "mismatch", Want: "2", Got: "0"}}
				if got.DriverErr != nil || got.Mismatch == nil || got.Mismatch.TraceIndex != 3 || got.Mismatch.Step != 1 || got.Mismatch.Action != "add" || !got.Mismatch.Picks.Has("amount") || !reflect.DeepEqual(got.Mismatch.Diffs, want) {
					t.Fatalf("mismatch = %+v, driver failure = %v", got.Mismatch, got.DriverErr)
				}
			} else if f := got.DriverErr; got.Mismatch != nil || f == nil || f.Phase != tc.phase || f.Step != 1 || f.Action != "add" || !strings.Contains(f.Err.Error(), tc.msg) {
				t.Fatalf("mismatch = %v, driver failure = %+v", got.Mismatch, f)
			}
		})
	}
	cfg := config(counter())
	cfg.Observe = nil
	if m := mbt.ReplayTrace(t, "unprojected", "", 0, tr, cfg).Mismatch; m == nil || m.Step != 0 || len(m.Diffs) != 1 || m.Diffs[0].Path != "hidden" {
		t.Fatalf("initial mismatch = %v", m)
	}
}

func TestExecuteCoverage(t *testing.T) {
	cfg := config(counter())
	cfg.RegressionsDir = t.TempDir()
	writeFile(t, cfg.RegressionsDir, "reg.itf.json", traceJSON)
	cfg.Require = map[string]mbt.CoverageGate{
		"z": {MinTraces: 2, Pred: func(tr *itf.Trace) bool { return tr.States[1].Action == "add" }},
		"a": {MinTraces: 1, Pred: func(*itf.Trace) bool { return true }},
	}
	got, err := mbt.Execute(t, cfg)
	want := []mbt.CoverageResult{{Scope: mbt.All, Name: "a", MinTraces: 1, ReachedTraces: 1, Passed: true}, {Scope: mbt.All, Name: "z", MinTraces: 2, ReachedTraces: 1}}
	if err != nil || got.Status != "coverage_insufficient" || got.TracesRun != 1 || got.PassedTraces != 1 || got.FailedTraces != 0 || !reflect.DeepEqual(got.Coverage, want) || got.ActionCoverage["add"] != (mbt.ActionStats{Steps: 1, Traces: 1}) {
		t.Fatalf("report = %+v, error = %v", got, err)
	}
}

func TestExecuteSavesFirstFailureAndReplaysIt(t *testing.T) {
	cfg := config(counter())
	cfg.RegressionsDir = t.TempDir()
	cfg.SaveFailureDir = filepath.Join(t.TempDir(), "saved")
	writeFile(t, cfg.RegressionsDir, "trace_2.itf.json", traceJSON)
	corruptModel := strings.Replace(traceJSON, `"#bigint":"2"`, `"#bigint":"3"`, 1)
	writeFile(t, cfg.RegressionsDir, "trace_3.itf.json", corruptModel)
	writeFile(t, cfg.RegressionsDir, "trace_10.itf.json", strings.Replace(corruptModel, `"#bigint":"3"`, `"#bigint":"4"`, 1))
	got, err := mbt.Execute(t, cfg)
	if err != nil || got.Status != "mismatch" || got.FailedTraces != 2 || got.FirstMismatch == nil || got.FirstMismatch.TraceIndex != 1 {
		t.Fatalf("report = %+v, error = %v", got, err)
	}
	files, err := os.ReadDir(cfg.SaveFailureDir)
	if err != nil || len(files) != 1 {
		t.Fatalf("saved files = %v, error = %v", files, err)
	}
	path := filepath.Join(cfg.SaveFailureDir, files[0].Name())
	data, err := os.ReadFile(path)
	if err != nil || !bytes.Equal(data, []byte(corruptModel)) {
		t.Fatalf("saved trace = %q, error = %v", data, err)
	}
	result, err := mbt.ReplayFile(t, path, cfg)
	if err != nil || result.Mismatch == nil || !reflect.DeepEqual(result.Mismatch.Diffs, got.FirstMismatch.Diffs) {
		t.Fatalf("saved replay = %+v, error = %v", result, err)
	}
	if _, err := mbt.ReplayFile(t, writeFile(t, t.TempDir(), "invalid.itf.json", "{}"), cfg); err == nil {
		t.Fatal("invalid ITF did not return a parse error")
	}
}

func TestRunQuintReplaysRegressionsBeforeGeneratedTraces(t *testing.T) {
	dir := t.TempDir()
	spec := writeFile(t, dir, "tiny.qnt", `module tiny {
  var x: int
  action init = x' = 0
  action step = x' = x + 1
  val good = x >= 0
}`)
	writeFile(t, dir, "regression.itf.json", strings.Replace(traceJSON, `"#bigint":"2"`, `"#bigint":"1"`, 1))
	var x int
	cfg := config(driver{
		reset:    func() error { x = 0; return nil },
		step:     func(string, itf.Picks) error { x++; return nil },
		snapshot: func() (map[string]int, error) { return map[string]int{"x": x}, nil },
	})
	cfg.Spec, cfg.Module, cfg.Invariant = spec, "tiny", "good"
	// A regression directory must not suppress default generation. The
	// deterministic spec always produces the same execution.
	cfg.MaxSteps, cfg.Seed, cfg.RegressionsDir = 5, "1", dir
	gate := mbt.CoverageGate{MinTraces: 1, Pred: func(*itf.Trace) bool { return true }}
	cfg.Require = map[string]mbt.CoverageGate{
		"all":       gate.In(mbt.All),
		"generated": gate.In(mbt.Generated),
		"saved":     gate.In(mbt.Saved),
		"unique":    gate.In(mbt.Unique),
	}
	artifacts := t.TempDir()
	t.Setenv(conformance.EnvArtifactDir, artifacts)
	got := mbt.Run(t, cfg)
	if got.Status != "conformance_passed" || got.TracesRun != 51 || got.PassedTraces != 51 || got.Results[0].Name != "regression" || got.Results[1].Index != 1 || got.QuintVersion == "" || len(got.SpecSHA256) != 64 || got.Seed != "1" || got.ActionCoverage["add"] != (mbt.ActionStats{Steps: 1, Traces: 1}) {
		t.Fatalf("report = %+v", got)
	}
	out, err := conformance.ReadDir(artifacts)
	if err != nil || len(out) != 1 {
		t.Fatalf("artifacts = %+v, error = %v", out, err)
	}
	a := out[0]
	if a.Method != "mbt" || a.Module != "tiny" || a.Invariant != "good" || a.MaxSteps != 5 || a.MaxSamples != 50 || a.GeneratedTraces != 50 || a.SavedTraces != 1 || a.UniqueTraces != 2 || !reflect.DeepEqual(a.Observe, cfg.Observe) {
		t.Fatalf("artifact = %+v", a)
	}
	counts := map[string]int{"all": 51, "generated": 50, "saved": 1, "unique": 2}
	for _, c := range a.Coverage {
		if c.Scope != c.Name || c.ReachedTraces != counts[c.Name] {
			t.Fatalf("unexpected coverage: %+v", c)
		}
		delete(counts, c.Name)
	}
	if len(counts) != 0 {
		t.Fatalf("missing coverage: %v", counts)
	}
}

func TestExecuteRejectsZeroStepGeneratedTracesAndPanickingGate(t *testing.T) {
	cfg := config(counter())
	cfg.TracesDir = t.TempDir()
	writeFile(t, cfg.TracesDir, "trace_0.itf.json", traceJSON)
	cfg.Require = map[string]mbt.CoverageGate{
		"boom": {MinTraces: 1, Pred: func(*itf.Trace) bool { panic("bad cast") }},
	}
	if _, err := mbt.Execute(t, cfg); err == nil || !strings.Contains(err.Error(), "panicked") {
		t.Fatalf("expected panicking gate error, got %v", err)
	}

	// Verify deadlocked Quint spec (0 steps across all generated traces) fails closed.
	dir := t.TempDir()
	spec := writeFile(t, dir, "deadlocked.qnt", `module deadlocked {
  var x: int
  action init = x' = 0
  action step = all { x > 100, x' = x + 1 }
  val ok = x == 0
}`)
	deadCfg := config(driver{
		reset:    func() error { return nil },
		step:     func(string, itf.Picks) error { return nil },
		snapshot: func() (map[string]int, error) { return map[string]int{"x": 0}, nil },
	})
	deadCfg.Spec, deadCfg.Module, deadCfg.Invariant = spec, "deadlocked", "ok"
	deadCfg.Traces, deadCfg.MaxSteps = 3, 5
	report, err := mbt.Execute(t, deadCfg)
	if err != nil {
		if os.Getenv("VERGO_REQUIRE_QUINT") != "1" && strings.Contains(err.Error(), "Quint not found") {
			t.Skip(err)
		}
		t.Fatal(err)
	}
	if report.Status != "coverage_insufficient" || report.Seed == "" {
		t.Fatalf("expected zero-step spec to fail closed with coverage_insufficient and recorded seed, got %+v", report)
	}
}

func TestSavedCampaignRequiresTransitions(t *testing.T) {
	cfg := config(counter())
	cfg.RegressionsDir = t.TempDir()
	writeFile(t, cfg.RegressionsDir, "init.itf.json", `{"states":[{"x":0}]}`)
	for _, allow := range []bool{false, true} {
		cfg.AllowZeroSteps = allow
		r, err := mbt.Execute(t, cfg)
		want := "coverage_insufficient"
		if allow {
			want = "conformance_passed"
		}
		if err != nil || r.Status != want {
			t.Fatalf("allow=%t: got %+v, %v", allow, r, err)
		}
	}
}

func TestRunEmitsConformanceArtifact(t *testing.T) {
	artifactDir := t.TempDir()
	t.Setenv(conformance.EnvArtifactDir, artifactDir)
	cfg := config(counter())
	cfg.TracesDir = t.TempDir()
	writeFile(t, cfg.TracesDir, "trace_0.itf.json", traceJSON)
	mbt.Run(t, cfg)
	artifacts, err := conformance.ReadDir(artifactDir)
	if err != nil || len(artifacts) != 1 {
		t.Fatalf("artifacts = %+v, err = %v", artifacts, err)
	}
	a := artifacts[0]
	if a.Kind != "mbt" || a.Test != t.Name() || a.Status != "conformance_passed" || a.TracesRun != 1 || a.PassedTraces != 1 {
		t.Fatalf("unexpected artifact: %+v", a)
	}
}

func TestCampaignPlanAndExplicitSavedOnly(t *testing.T) {
	cfg := config(counter())
	cfg.RegressionsDir = t.TempDir()
	writeFile(t, cfg.RegressionsDir, "reg.itf.json", traceJSON)
	cfg.Spec = writeFile(t, cfg.RegressionsDir, "probe.qnt", "module probe {}")
	plan, err := mbt.Plan(cfg)
	if err != nil || plan.Traces != 50 || plan.MaxSamples != 50 || plan.MaxSteps != 25 || !plan.Synctest {
		t.Fatalf("default plan = %+v, err = %v", plan, err)
	}
	cfg.SavedOnly = true
	plan, err = mbt.Plan(cfg)
	if err != nil || plan.Traces != 0 || plan.MaxSteps != 0 || plan.MaxSamples != 0 {
		t.Fatalf("saved plan = %+v, err = %v", plan, err)
	}
	t.Setenv("VERGO_QUINT_BIN", filepath.Join(t.TempDir(), "missing"))
	got := mbt.Run(t, cfg)
	if got.TracesRun != 1 || got.GeneratedTraces != 0 || got.QuintVersion != "" || got.SpecSHA256 == "" {
		t.Fatalf("saved-only = %+v", got)
	}
	for _, field := range []string{"Traces", "MaxSamples", "MaxSteps", "Seed"} {
		bad := cfg
		switch field {
		case "Traces":
			bad.Traces = 1
		case "MaxSamples":
			bad.MaxSamples = 1
		case "MaxSteps":
			bad.MaxSteps = 1
		case "Seed":
			bad.Seed = "1"
		}
		if _, err := mbt.Plan(bad); err == nil {
			t.Fatalf("accepted SavedOnly and %s", field)
		}
	}
	for _, scope := range []mbt.CoverageScope{mbt.Generated, "typo"} {
		cfg.Require = map[string]mbt.CoverageGate{"invalid": {Scope: scope, MinTraces: 1, Pred: func(*itf.Trace) bool { return true }}}
		if _, err := mbt.Plan(cfg); err == nil {
			t.Fatalf("accepted %q in saved-only plan", scope)
		}
	}
}

func TestCampaignRejectsRepeatedInput(t *testing.T) {
	cfg := config(counter())
	cfg.RegressionsDir = t.TempDir()
	writeFile(t, cfg.RegressionsDir, "one.itf.json", traceJSON)
	cfg.TracesDir = cfg.RegressionsDir + "/."
	if _, err := mbt.Execute(t, cfg); err == nil || !strings.Contains(err.Error(), "same directory") {
		t.Fatalf("accepted directory alias: %v", err)
	}
	cfg.TracesDir = t.TempDir()
	writeFile(t, cfg.TracesDir, "two.itf.json", strings.Replace(traceJSON, `"vars"`, `"#meta":{"timestamp":42}, "vars"`, 1))
	if _, err := mbt.Execute(t, cfg); err == nil || !strings.Contains(err.Error(), "duplicate saved execution") {
		t.Fatalf("accepted duplicate execution: %v", err)
	}
}

func TestInvalidQuintOverrideFailsRun(t *testing.T) {
	if os.Getenv("MBT_INVALID_QUINT_CHILD") == "1" {
		cfg := config(counter())
		cfg.Spec = writeFile(t, t.TempDir(), "probe.qnt", "module probe {}")
		mbt.Run(t, cfg)
		return
	}
	// A t.Skip would return exit status zero even with a bad override.
	cmd := exec.Command(os.Args[0], "-test.run=^TestInvalidQuintOverrideFailsRun$")
	cmd.Env = append(os.Environ(), "MBT_INVALID_QUINT_CHILD=1", "VERGO_REQUIRE_QUINT=0", "VERGO_QUINT_BIN="+filepath.Join(t.TempDir(), "missing"))
	if out, err := cmd.CombinedOutput(); err == nil || !bytes.Contains(out, []byte("MBT requires Quint")) {
		t.Fatalf("bad Quint override did not fail: %v, %s", err, out)
	}
}
