package mbt

import (
	"errors"
	"fmt"
	"io"
	"os"
	"path/filepath"
	"slices"
	"testing"
	"time"

	"github.com/nickethier/vergo/internal/conformance"
	"github.com/nickethier/vergo/internal/quint"
	"github.com/nickethier/vergo/pkg/itf"
)

// CoverageGate requires a minimum number of replayed traces matching Pred.
type CoverageGate struct {
	MinTraces int
	Pred      func(*itf.Trace) bool
}

// Config describes a replay campaign. Directories run before generated traces.
// With a spec and no regression directory, zero Traces defaults to 50.
// Zero MaxSteps defaults to 25; synctest is on unless disabled.
type Config[S any] struct {
	Spec            string
	Module          string
	Invariant       string
	Traces          int
	MaxSamples      int
	MaxSteps        int
	Seed            string
	DisableSynctest bool
	AllowZeroSteps  bool
	Observe         []string
	Require         map[string]CoverageGate
	RegressionsDir  string
	TracesDir       string
	SaveFailureDir  string
	NewDriver       func() Driver[S]
}

// ActionStats counts attempted steps and distinct traces that attempted an action.
type ActionStats struct {
	Steps  int
	Traces int
}

// CoverageResult records whether a named coverage gate passed.
type CoverageResult struct {
	Name          string
	MinTraces     int
	ReachedTraces int
	Passed        bool
}

// Report aggregates trace outcomes and coverage for a campaign.
type Report struct {
	Status          string
	Spec            string
	SpecSHA256      string
	SavedTraceDirs  map[string][]string
	SavedTraceFiles map[string]string
	QuintVersion    string
	Seed           string
	TracesRun      int
	PassedTraces   int
	FailedTraces   int
	TotalDuration  time.Duration
	Results        []TraceResult
	ActionCoverage map[string]ActionStats
	Coverage       []CoverageResult
	FirstMismatch  *Mismatch
	FirstDriverErr *DriverFailure
}

// Reaching counts traces for which pred returns true.
func Reaching(traces []*itf.Trace, pred func(*itf.Trace) bool) int {
	n := 0
	for _, tr := range traces {
		if pred(tr) {
			n++
		}
	}
	return n
}

// Execute runs a campaign without failing or skipping the test for its outcome.
// Configuration, file, and Quint errors are returned separately from replay outcomes.
func Execute[S any](t *testing.T, cfg Config[S]) (Report, error) {
	t.Helper()
	return execute(t, cfg, nil)
}

func execute[S any](t *testing.T, cfg Config[S], runner *quint.Runner) (report Report, err error) {
	t.Helper()
	start := time.Now()
	defer func() { report.TotalDuration = time.Since(start) }()
	report = Report{Spec: cfg.Spec, Seed: cfg.Seed, ActionCoverage: make(map[string]ActionStats)}
	if cfg.NewDriver == nil {
		return report, errors.New("MBT requires NewDriver")
	}
	if cfg.Traces < 0 || cfg.MaxSteps < 0 || cfg.MaxSamples < 0 {
		return report, errors.New("MBT requires non-negative Traces, MaxSteps, and MaxSamples")
	}
	if cfg.Traces > 0 && cfg.Spec == "" {
		return report, errors.New("MBT requires Spec to generate traces")
	}
	if cfg.Spec != "" && cfg.Traces == 0 && cfg.RegressionsDir == "" {
		cfg.Traces = 50
	}
	if cfg.MaxSteps == 0 {
		cfg.MaxSteps = 25
	}
	names := make([]string, 0, len(cfg.Require))
	for name := range cfg.Require {
		names = append(names, name)
	}
	slices.Sort(names)
	for _, name := range names {
		if gate := cfg.Require[name]; gate.MinTraces < 0 || gate.Pred == nil {
			return report, fmt.Errorf("MBT coverage gate %q requires a predicate and a non-negative MinTraces", name)
		}
	}
	if cfg.Spec != "" {
		report.SpecSHA256, _, err = quint.SpecClosureSHA256(cfg.Spec)
		if err != nil {
			return report, fmt.Errorf("hash MBT spec: %w", err)
		}
	}

	var replayed []*itf.Trace
	var totalSteps, generatedSteps int
	var saveErr error
	replayOne := func(tr itf.NamedTrace, fromSpec bool) {
		result := ReplayTrace(t, tr.Name, tr.Path, report.TracesRun, tr.Trace, cfg)
		replayed = append(replayed, tr.Trace)
		totalSteps += result.Steps
		if fromSpec {
			generatedSteps += result.Steps
		}
		report.addResult(result, tr.Trace)
		if !result.OK() && report.FailedTraces == 1 && cfg.SaveFailureDir != "" {
			var saved string
			saved, saveErr = saveFailure(cfg.SaveFailureDir, result.Path)
			if saveErr == nil {
				t.Logf("saved failing MBT trace to %s", saved)
			}
		}
	}
	defer func() { err = errors.Join(err, saveErr) }()
	for _, dir := range []string{cfg.RegressionsDir, cfg.TracesDir} {
		if dir == "" {
			continue
		}
		if report.SavedTraceDirs == nil {
			report.SavedTraceDirs = make(map[string][]string)
		}
		if report.SavedTraceFiles == nil {
			report.SavedTraceFiles = make(map[string]string)
		}
		traces, err := itf.ReadDir(dir)
		if err != nil {
			return report, fmt.Errorf("read MBT traces from %q: %w", dir, err)
		}
		members := make([]string, 0, len(traces))
		for _, tr := range traces {
			members = append(members, filepath.Base(tr.Path))
			report.SavedTraceFiles[tr.Path] = tr.SHA256
			replayOne(tr, false)
		}
		slices.Sort(members)
		report.SavedTraceDirs[dir] = members
	}
	if cfg.Traces > 0 {
		if runner == nil {
			runner, err = quint.Resolve()
			if err != nil {
				return report, err
			}
		}
		report.QuintVersion, err = runner.Version(t.Context())
		if err != nil {
			return report, err
		}
		generated, err := runner.GenerateMBT(t.Context(), quint.GenerateOpts{
			Spec: cfg.Spec, Main: cfg.Module, Invariant: cfg.Invariant, OutDir: t.TempDir(),
			Traces: cfg.Traces, MaxSamples: cfg.MaxSamples, MaxSteps: cfg.MaxSteps, Seed: cfg.Seed,
		})
		if err != nil {
			return report, err
		}
		afterDigest, _, err := quint.SpecClosureSHA256(cfg.Spec)
		if err != nil {
			return report, fmt.Errorf("re-hash MBT spec: %w", err)
		}
		if afterDigest != report.SpecSHA256 {
			return report, errors.New("MBT Quint spec changed during trace generation")
		}
		report.Seed = generated.Seed
		for _, path := range generated.TraceFiles {
			tr, err := readTrace(path)
			if err != nil {
				return report, fmt.Errorf("read generated MBT trace: %w", err)
			}
			replayOne(tr, true)
		}
	}
	if report.TracesRun == 0 {
		return report, errors.New("MBT replayed no traces; supply a spec or a directory with *.itf.json files")
	}

	coveragePassed := true
	if !cfg.AllowZeroSteps && (totalSteps == 0 || (cfg.Traces > 0 && generatedSteps == 0)) {
		report.Coverage = append(report.Coverage, CoverageResult{Name: "transitions", MinTraces: 1, ReachedTraces: 0, Passed: false})
		coveragePassed = false
	}
	for _, name := range names {
		gate := cfg.Require[name]
		reached, predErr := evalCoverageGate(replayed, name, gate.Pred)
		if predErr != nil {
			return report, predErr
		}
		passed := reached >= gate.MinTraces
		report.Coverage = append(report.Coverage, CoverageResult{name, gate.MinTraces, reached, passed})
		coveragePassed = coveragePassed && passed
	}
	switch {
	case report.FirstDriverErr != nil:
		report.Status = "driver_error"
	case report.FirstMismatch != nil:
		report.Status = "mismatch"
	case !coveragePassed:
		report.Status = "coverage_insufficient"
	default:
		report.Status = "conformance_passed"
	}
	return report, nil
}

func (r *Report) addResult(result TraceResult, tr *itf.Trace) {
	r.Results = append(r.Results, result)
	r.TracesRun++
	if result.OK() {
		r.PassedTraces++
	} else {
		r.FailedTraces++
		if r.FirstMismatch == nil {
			r.FirstMismatch = result.Mismatch
		}
		if r.FirstDriverErr == nil {
			r.FirstDriverErr = result.DriverErr
		}
	}
	if result.Steps == 0 {
		return
	}
	seen := make(map[string]bool)
	for _, st := range tr.States[1 : result.Steps+1] {
		stats := r.ActionCoverage[st.Action]
		stats.Steps++
		if !seen[st.Action] {
			stats.Traces++
			seen[st.Action] = true
		}
		r.ActionCoverage[st.Action] = stats
	}
}

func saveFailure(dir, source string) (string, error) {
	if err := os.MkdirAll(dir, 0o700); err != nil {
		return "", fmt.Errorf("create MBT failure directory: %w", err)
	}
	in, err := os.Open(source)
	if err != nil {
		return "", fmt.Errorf("open failing MBT trace: %w", err)
	}
	defer in.Close()
	out, err := os.CreateTemp(dir, "failure-*.itf.json")
	if err != nil {
		return "", fmt.Errorf("create saved MBT trace: %w", err)
	}
	_, copyErr := io.Copy(out, in)
	if err := errors.Join(copyErr, out.Close()); err != nil {
		return "", fmt.Errorf("write saved MBT trace: %w", errors.Join(err, os.Remove(out.Name())))
	}
	return out.Name(), nil
}

func evalCoverageGate(traces []*itf.Trace, name string, pred func(*itf.Trace) bool) (reached int, err error) {
	defer func() {
		if r := recover(); r != nil {
			err = fmt.Errorf("MBT coverage gate %q panicked: %v", name, r)
		}
	}()
	return Reaching(traces, pred), nil
}

// Run executes a campaign and fails the test unless conformance and coverage pass.
// When Quint is unavailable, saved traces in RegressionsDir and TracesDir still
// run before skipping Quint trace generation unless VERGO_REQUIRE_QUINT=1.
func Run[S any](t *testing.T, cfg Config[S]) Report {
	t.Helper()
	var runner *quint.Runner
	if cfg.Spec != "" {
		var err error
		runner, err = quint.Resolve()
		if err != nil {
			if os.Getenv("VERGO_REQUIRE_QUINT") == "1" {
				t.Fatalf("MBT requires Quint: %v (install Quint or set VERGO_QUINT_BIN)", err)
			}
			if cfg.RegressionsDir != "" || cfg.TracesDir != "" {
				savedCfg := cfg
				savedCfg.Spec = ""
				savedCfg.Traces = 0
				savedCfg.Require = nil
				savedReport, savedErr := execute(t, savedCfg, nil)
				if savedErr != nil || savedReport.Status != "conformance_passed" {
					failCampaign(t, savedReport, savedErr)
				}
				t.Skipf("MBT replayed %d saved trace(s), skipped Quint generation: %v (install Quint or set VERGO_QUINT_BIN)", savedReport.TracesRun, err)
			}
			t.Skipf("MBT requires Quint: %v (install Quint or set VERGO_QUINT_BIN)", err)
		}
	}
	report, err := execute(t, cfg, runner)
	if emitErr := emitMBTArtifact(t.Name(), report, err); emitErr != nil {
		err = errors.Join(err, emitErr)
	}
	if err != nil || report.Status != "conformance_passed" {
		failCampaign(t, report, err)
	}
	return report
}

func emitMBTArtifact(testName string, report Report, runErr error) error {
	status := report.Status
	if status == "" {
		status = "driver_error"
	}
	cov := make([]conformance.CoverageEntry, 0, len(report.Coverage))
	for _, c := range report.Coverage {
		cov = append(cov, conformance.CoverageEntry{
			Name:          c.Name,
			MinTraces:     c.MinTraces,
			ReachedTraces: c.ReachedTraces,
			Passed:        c.Passed,
		})
	}
	var errMsg string
	switch {
	case runErr != nil:
		errMsg = runErr.Error()
	case report.FirstDriverErr != nil:
		errMsg = report.FirstDriverErr.String()
	case report.FirstMismatch != nil:
		errMsg = report.FirstMismatch.String()
	}
	return conformance.Emit(conformance.Artifact{
		Version:      1,
		Kind:         "mbt",
		Test:         testName,
		Status:       status,
		Spec:         report.Spec,
		SpecSHA256:   report.SpecSHA256,
		TraceDirs:    report.SavedTraceDirs,
		TraceFiles:   report.SavedTraceFiles,
		QuintVersion: report.QuintVersion,
		Seed:         report.Seed,
		TracesRun:    report.TracesRun,
		PassedTraces: report.PassedTraces,
		FailedTraces: report.FailedTraces,
		Coverage:     cov,
		DurationMS:   report.TotalDuration.Milliseconds(),
		Error:        errMsg,
	})
}

func failCampaign(t *testing.T, report Report, err error) {
	t.Helper()
	var details []error
	details = append(details, err, driverError(report.FirstDriverErr), mismatchError(report.FirstMismatch))
	for _, gate := range report.Coverage {
		if !gate.Passed {
			details = append(details, fmt.Errorf("coverage gate %q reached %d traces; requires %d", gate.Name, gate.ReachedTraces, gate.MinTraces))
		}
	}
	if report.Status == "" {
		t.Fatalf("MBT campaign could not finish: %v", errors.Join(details...))
	}
	t.Fatalf("MBT %s (%d passed, %d failed):\n%v", report.Status, report.PassedTraces, report.FailedTraces, errors.Join(details...))
}
