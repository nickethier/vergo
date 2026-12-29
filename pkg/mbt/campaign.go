package mbt

import (
	"cmp"
	"errors"
	"fmt"
	"os"
	"os/exec"
	"path/filepath"
	"slices"
	"strings"
	"sync/atomic"
	"testing"
	"time"

	"github.com/nickethier/vergo/pkg/internal/conformance"
	"github.com/nickethier/vergo/pkg/internal/quint"
	"github.com/nickethier/vergo/pkg/itf"
)

// CoverageScope selects the executions counted by a coverage gate.
type CoverageScope string

const (
	All       CoverageScope = "all"       // All replays, including repeated generated executions.
	Saved     CoverageScope = "saved"     // Historical replays from both saved directories, including annotated traces.
	Generated CoverageScope = "generated" // Only freshly generated traces.
	Unique    CoverageScope = "unique"    // Distinct executions across both sources.
)

// CoverageGate requires a positive number of replayed traces matching Pred.
// Scope defaults to Generated if the campaign generates, All otherwise.
// Only Generated witnesses current-model coverage. Explicit All and Unique
// include historical cases. Use Unique to count a given sequence of actions,
// picks and model states only once, regardless of ITF metadata.
type CoverageGate struct {
	MinTraces int
	Pred      func(*itf.Trace) bool
	Scope     CoverageScope
}

// In returns a copy of this gate restricted to scope.
func (g CoverageGate) In(scope CoverageScope) CoverageGate {
	g.Scope = scope
	return g
}

// Config describes a replay campaign. RegressionsDir and TracesDir run
// before generation. Duplicate saved executions are configuration errors.
// With a Spec, zero Traces defaults to 50 even if saved traces are present.
// Set SavedOnly to disable generation explicitly. Without a Spec, the
// campaign always runs saved traces only. Omit Traces, MaxSamples,
// MaxSteps and Seed for saved-only runs.
// Zero MaxSteps defaults to 25. MaxSamples is at least Traces. Synctest
// is on unless disabled. Run saves the first failing replay under
// .vergo/failures by default. Set SaveFailureDir for a raw ITF copy in
// a specific directory. Execute saves only when SaveFailureDir is set.
type Config[S any] struct {
	Spec            string
	Module          string
	Invariant       string
	Traces          int
	SavedOnly       bool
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

	autoSave bool
	step     *atomic.Int64 // The current step of a replay that something watches.
}

// CampaignPlan describes the effective inputs before any driver or Quint
// process starts. Traces is the requested number of generated traces. All
// generation bounds are zero in a saved-only campaign.
type CampaignPlan struct {
	Spec, Module, Invariant      string
	RegressionsDir, TracesDir    string
	Traces, MaxSamples, MaxSteps int
	Seed                         string
	Synctest, AllowZeroSteps     bool
	Observe                      []string
	Gates                        []GatePlan
}

// GatePlan is the resolved requirement for a named scenario.
type GatePlan struct {
	Name      string
	Scope     CoverageScope
	MinTraces int
}

// Plan validates and resolves the campaign without reading trace contents.
func Plan[S any](cfg Config[S]) (CampaignPlan, error) {
	var plan CampaignPlan
	if cfg.NewDriver == nil {
		return plan, errors.New("MBT requires NewDriver")
	}
	if cfg.Traces < 0 || cfg.MaxSteps < 0 || cfg.MaxSamples < 0 {
		return plan, errors.New("MBT requires non-negative Traces, MaxSteps, and MaxSamples")
	}
	generate := cfg.Spec != "" && !cfg.SavedOnly
	saved := cfg.RegressionsDir != "" || cfg.TracesDir != ""
	if !generate && (cfg.Traces != 0 || cfg.MaxSamples != 0 || cfg.MaxSteps != 0 || cfg.Seed != "") {
		return plan, errors.New("MBT Traces, MaxSamples, MaxSteps and Seed require Spec and conflict with SavedOnly")
	}
	if !generate && !saved {
		return plan, errors.New("MBT requires generation or a saved trace directory")
	}
	if cfg.RegressionsDir != "" && cfg.TracesDir != "" {
		a, err := os.Stat(cfg.RegressionsDir)
		if err != nil {
			return plan, err
		}
		b, err := os.Stat(cfg.TracesDir)
		if err != nil {
			return plan, err
		}
		// ReadDir is non-recursive. Only aliases of the same directory
		// overlap, including symlinks and paths with different spellings.
		if os.SameFile(a, b) {
			return plan, errors.New("MBT RegressionsDir and TracesDir refer to the same directory")
		}
	}
	plan = CampaignPlan{
		Spec: cfg.Spec, Module: cfg.Module, Invariant: cfg.Invariant,
		RegressionsDir: cfg.RegressionsDir, TracesDir: cfg.TracesDir,
		Synctest: !cfg.DisableSynctest, AllowZeroSteps: cfg.AllowZeroSteps,
		Observe: slices.Clone(cfg.Observe),
	}
	if generate {
		plan.Traces, plan.MaxSteps, plan.Seed = cfg.Traces, cfg.MaxSteps, cfg.Seed
		if plan.Traces == 0 {
			plan.Traces = 50
		}
		if plan.MaxSteps == 0 {
			plan.MaxSteps = 25
		}
		plan.MaxSamples = max(cfg.MaxSamples, plan.Traces)
	}
	names := make([]string, 0, len(cfg.Require))
	for name := range cfg.Require {
		names = append(names, name)
	}
	slices.Sort(names)
	for _, name := range names {
		gate := cfg.Require[name]
		if name == "" || gate.MinTraces <= 0 || gate.Pred == nil {
			return CampaignPlan{}, fmt.Errorf("MBT coverage gate %q requires a name, a predicate and a positive MinTraces", name)
		}
		if gate.Scope == "" {
			gate.Scope = All
			if generate {
				gate.Scope = Generated
			}
		}
		switch gate.Scope {
		case All, Unique:
		case Saved:
			if !saved {
				return CampaignPlan{}, fmt.Errorf("MBT coverage gate %q requires a saved trace directory", name)
			}
		case Generated:
			if !generate {
				return CampaignPlan{}, fmt.Errorf("MBT coverage gate %q requires generated traces", name)
			}
		default:
			return CampaignPlan{}, fmt.Errorf("MBT coverage gate %q has invalid scope %q", name, gate.Scope)
		}
		plan.Gates = append(plan.Gates, GatePlan{name, gate.Scope, gate.MinTraces})
	}
	return plan, nil
}

// ActionStats counts attempted steps and distinct traces that attempted an action.
type ActionStats struct {
	Steps  int
	Traces int
}

// CoverageResult records whether a named coverage gate passed.
type CoverageResult struct {
	Scope         CoverageScope
	Name          string
	MinTraces     int
	ReachedTraces int
	Passed        bool
}

// SavedSource describes a saved execution and its optional replay annotation.
// All three kinds (raw, annotated and promoted) count as historical.
type SavedSource = conformance.SavedSource

// TimelineStep is one step that led to a failure.
type TimelineStep = conformance.TimelineStep

// Report aggregates trace outcomes and coverage for a campaign.
type Report struct {
	Status          string
	Spec            string
	Module          string
	Invariant       string
	Observe         []string
	MaxSteps        int
	MaxSamples      int
	GeneratedTraces int
	SavedTraces     int // historical replay, independent of model reachability
	AnnotatedTraces int // subset of SavedTraces with a checked replay identity
	UniqueTraces    int
	Timeline        []TimelineStep // The steps up to the first failure, without the middle of a very long trace.
	FailurePath     string
	SpecSHA256      string
	SavedTraceDirs  map[string][]string
	SavedTraceFiles map[string]string
	SavedSources    map[string]SavedSource // indexed by the same paths as SavedTraceFiles
	QuintVersion    string
	Seed            string
	TracesRun       int
	PassedTraces    int
	FailedTraces    int
	TotalDuration   time.Duration
	Results         []TraceResult
	ActionCoverage  map[string]ActionStats
	UntestedActions []string // Actions with a handler that no replayed trace reached.
	Coverage        []CoverageResult
	FirstMismatch   *Mismatch
	FirstDriverErr  *DriverFailure

	longest int
	failure *conformance.Failure
	keepIn  string // RegressionsDir, if the first failure is not from there.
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
	plan, err := Plan(cfg)
	if err != nil {
		return Report{}, err
	}
	return execute(t, cfg, plan, nil)
}

func execute[S any](t *testing.T, cfg Config[S], plan CampaignPlan, runner *quint.Runner) (report Report, err error) {
	t.Helper()
	start := time.Now()
	defer func() { report.TotalDuration = time.Since(start) }()
	report = Report{
		Spec: plan.Spec, Module: plan.Module, Invariant: plan.Invariant, Observe: plan.Observe,
		MaxSteps: plan.MaxSteps, MaxSamples: plan.MaxSamples, Seed: plan.Seed, ActionCoverage: make(map[string]ActionStats),
	}
	if cfg.Spec != "" {
		report.SpecSHA256, _, err = quint.SpecClosureSHA256(cfg.Spec)
		if err != nil {
			return report, fmt.Errorf("hash MBT spec: %w", err)
		}
	}

	binding := replayConfig(cfg, os.Getenv(conformance.EnvTarget), t.Name(), report.SpecSHA256)
	var replayed, unique []*itf.Trace
	seen := make(map[string]string)
	var totalSteps, generatedSteps int
	var saveErr error
	var bound []string
	replayOne := func(tr itf.NamedTrace, fromSpec bool) error {
		saved, err := conformance.CheckBinding(tr.Trace, binding)
		if errors.As(err, new(*conformance.StaleTrace)) {
			target := cmp.Or(binding.Target, "ID")
			return fmt.Errorf("%s: %w.\n\nTo keep them, let the current model compute the same steps again:\n\n  vergo regress update -target %s -test %s", tr.Path, err, target, t.Name())
		}
		if err != nil {
			return fmt.Errorf("MBT trace %q: %w", tr.Path, err)
		}
		sum := tr.Trace.ExecutionSHA256()
		if first, ok := seen[sum]; !ok {
			seen[sum] = tr.Path
			unique = append(unique, tr.Trace)
			report.UniqueTraces++
		} else if !fromSpec {
			return fmt.Errorf("MBT duplicate saved execution in %q and %q", first, tr.Path)
		}
		run := cfg
		stop := func() {}
		if !cfg.DisableSynctest && os.Getenv(conformance.EnvArtifactDir) != "" {
			run.step = new(atomic.Int64)
			stop = watchSteps(run.step, func(step int, stacks string) {
				report.Timeline = conformance.Timeline(tr.Trace, step)
				if fromSpec {
					report.keepIn = cfg.RegressionsDir
				}
				if err := persistFailure(t, cfg, &report, tr, fromSpec); err != nil {
					fmt.Fprintln(os.Stderr, err)
				}
				endStuck(report, plan.Seed != "", t.Name(), explainStuck(stacks))
			})
		}
		result := replayTrace(t, tr.Name, tr.Path, report.TracesRun, tr.Trace, run)
		stop()
		if result.bound != nil {
			bound = result.bound
		}
		replayed = append(replayed, tr.Trace)
		totalSteps += result.Steps
		if fromSpec {
			generatedSteps += result.Steps
			report.longest = max(report.longest, len(tr.Trace.States)-1)
			report.GeneratedTraces++
		} else {
			report.SavedSources[tr.Path] = conformance.NewSavedSource(sum, saved)
			report.SavedTraces++
			if saved != nil {
				report.AnnotatedTraces++
			}
		}
		report.addResult(result, tr.Trace)
		if !result.OK() && report.FailedTraces == 1 {
			report.failure, report.Timeline = explainFailure(result, tr.Trace)
			if fromSpec {
				report.keepIn = cfg.RegressionsDir
			}
			saveErr = persistFailure(t, cfg, &report, tr, fromSpec)
		}
		return nil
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
			report.SavedSources = make(map[string]SavedSource)
		}
		traces, err := itf.ReadDir(dir)
		if errors.Is(err, os.ErrNotExist) {
			return report, fmt.Errorf("there is no directory %s. Create it for the runs that vergo regress add keeps, or take it out of the mbt.Config", dir)
		}
		if err != nil {
			return report, fmt.Errorf("read MBT traces from %q: %w", dir, err)
		}
		members := make([]string, 0, len(traces))
		for _, tr := range traces {
			members = append(members, filepath.Base(tr.Path))
			report.SavedTraceFiles[tr.Path] = tr.SHA256
			if err := replayOne(tr, false); err != nil {
				return report, err
			}
		}
		slices.Sort(members)
		report.SavedTraceDirs[dir] = members
	}
	if plan.Traces > 0 {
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
			Traces: plan.Traces, MaxSamples: plan.MaxSamples, MaxSteps: plan.MaxSteps, Seed: plan.Seed,
		})
		if violation := new(quint.InvariantError); errors.As(err, &violation) {
			report.Status = "model_violation"
			report.failure, report.Timeline = explainViolation(violation, cfg.Invariant)
		}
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
			if err := replayOne(tr, true); err != nil {
				return report, err
			}
		}
	}
	if report.TracesRun == 0 {
		return report, errors.New("MBT replayed no traces; supply a spec or a directory with *.itf.json files")
	}

	for _, action := range bound {
		if _, ran := report.ActionCoverage[action]; !ran {
			report.UntestedActions = append(report.UntestedActions, action)
		}
	}
	coveragePassed := true
	if !cfg.AllowZeroSteps && (totalSteps == 0 || (plan.Traces > 0 && generatedSteps == 0)) {
		scope := Saved
		if plan.Traces > 0 {
			scope = Generated
		}
		report.Coverage = append(report.Coverage, CoverageResult{Scope: scope, Name: "transitions", MinTraces: 1})
		coveragePassed = false
	}
	for _, gate := range plan.Gates {
		traces := replayed
		switch gate.Scope {
		case Generated:
			traces = replayed[report.SavedTraces:]
		case Saved:
			traces = replayed[:report.SavedTraces]
		case Unique:
			traces = unique
		}
		reached, predErr := evalCoverageGate(traces, gate.Name, cfg.Require[gate.Name].Pred)
		if predErr != nil {
			return report, predErr
		}
		passed := reached >= gate.MinTraces
		report.Coverage = append(report.Coverage, CoverageResult{Scope: gate.Scope, Name: gate.Name, MinTraces: gate.MinTraces, ReachedTraces: reached, Passed: passed})
		coveragePassed = coveragePassed && passed
	}
	if report.failure == nil && !coveragePassed {
		report.failure = explainCoverage(&report)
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

func evalCoverageGate(traces []*itf.Trace, name string, pred func(*itf.Trace) bool) (reached int, err error) {
	defer func() {
		if r := recover(); r != nil {
			err = fmt.Errorf("MBT coverage gate %q panicked: %v", name, r)
		}
	}()
	return Reaching(traces, pred), nil
}

// Run executes a campaign and fails the test unless conformance and coverage pass.
// When generation needs Quint and it is missing from PATH, Run replays
// saved traces and checks Saved gates before skipping. VERGO_REQUIRE_QUINT=1
// and explicit invalid VERGO_QUINT_BIN settings make absence a failure.
func Run[S any](t *testing.T, cfg Config[S]) Report {
	t.Helper()
	cfg.autoSave = true
	if report, ok := replayOverride(t, cfg); ok {
		return report
	}
	plan, err := Plan(cfg)
	if err != nil {
		t.Fatal(err)
	}
	var runner *quint.Runner
	if plan.Traces > 0 {
		runner, err = quint.Resolve()
		if err != nil {
			if os.Getenv("VERGO_REQUIRE_QUINT") == "1" || os.Getenv("VERGO_QUINT_BIN") != "" || !errors.Is(err, exec.ErrNotFound) {
				t.Fatalf("MBT requires Quint: %v", err)
			}
			if cfg.RegressionsDir != "" || cfg.TracesDir != "" {
				savedCfg := cfg
				savedCfg.SavedOnly = true
				savedCfg.Traces, savedCfg.MaxSamples, savedCfg.MaxSteps, savedCfg.Seed = 0, 0, 0, ""
				savedCfg.Require = make(map[string]CoverageGate)
				for name, gate := range cfg.Require {
					if gate.Scope == Saved {
						savedCfg.Require[name] = gate
					}
				}
				savedReport, savedErr := Execute(t, savedCfg)
				if savedErr != nil || savedReport.Status != "conformance_passed" {
					failCampaign(t, savedReport, savedErr)
				}
				t.Skipf("MBT replayed %d saved trace(s), skipped Quint generation: %v", savedReport.TracesRun, err)
			}
			t.Skipf("MBT requires Quint: %v", err)
		}
	}
	report, err := execute(t, cfg, plan, runner)
	if err != nil && report.failure == nil {
		report.failure = &conformance.Failure{Kind: conformance.FailSetup, Message: err.Error()}
	}
	if report.failure != nil && report.FailedTraces > 0 {
		report.failure.Failed, report.failure.Ran = report.FailedTraces, report.TracesRun
	}
	if emitErr := emitMBTArtifact(t.Name(), report, err, plan.Seed != ""); emitErr != nil {
		err = errors.Join(err, emitErr)
	}
	if err != nil || report.Status != "conformance_passed" {
		failCampaign(t, report, err)
	}
	if len(report.UntestedActions) > 0 {
		t.Logf("MBT never tested these actions, because no trace reached them: %s", strings.Join(report.UntestedActions, ", "))
	}
	return report
}

func emitMBTArtifact(testName string, report Report, runErr error, seedFixed bool) error {
	status := report.Status
	if status == "" {
		status = "driver_error"
	}
	cov := make([]conformance.CoverageEntry, 0, len(report.Coverage))
	for _, c := range report.Coverage {
		cov = append(cov, conformance.CoverageEntry{
			Name:          c.Name,
			Scope:         string(c.Scope),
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
		Version:         1,
		Kind:            "mbt",
		Method:          "mbt",
		Module:          report.Module,
		Invariant:       report.Invariant,
		Observe:         report.Observe,
		UntestedActions: report.UntestedActions,
		GeneratedTraces: report.GeneratedTraces,
		SavedTraces:     report.SavedTraces,
		AnnotatedTraces: report.AnnotatedTraces,
		UniqueTraces:    report.UniqueTraces,
		MaxSteps:        report.MaxSteps,
		MaxSamples:      report.MaxSamples,
		FailurePath:     report.FailurePath,
		RegressionsDir:  report.keepIn,
		LongestTrace:    report.longest,
		SeedFixed:       seedFixed,
		Failure:         report.failure,
		Timeline:        report.Timeline,
		Test:            testName,
		Status:          status,
		Spec:            report.Spec,
		SpecSHA256:      report.SpecSHA256,
		TraceDirs:       report.SavedTraceDirs,
		TraceFiles:      report.SavedTraceFiles,
		Sources:         report.SavedSources,
		QuintVersion:    report.QuintVersion,
		Seed:            report.Seed,
		TracesRun:       report.TracesRun,
		PassedTraces:    report.PassedTraces,
		FailedTraces:    report.FailedTraces,
		Coverage:        cov,
		DurationMS:      report.TotalDuration.Milliseconds(),
		Error:           errMsg,
	})
}

func failCampaign(t *testing.T, report Report, err error) {
	t.Helper()
	f := report.failure
	if f == nil {
		t.Fatalf("MBT campaign could not finish: %v", err)
	}
	if os.Getenv(conformance.EnvArtifactDir) != "" {
		t.Fatal(conformance.Recorded)
	}
	var out strings.Builder
	fmt.Fprintf(&out, "%s\n\n%s\n", f.Headline(), f.Text(report.Timeline))
	if err != nil && f.Kind != conformance.FailSetup && f.Kind != conformance.FailModel {
		fmt.Fprintf(&out, "\n%v\n", err)
	}
	if report.FailurePath != "" {
		fmt.Fprintf(&out, "\nThese steps are saved in %s.", report.FailurePath)
	}
	if report.Seed != "" {
		fmt.Fprintf(&out, "\nThe seed was %s.", report.Seed)
	}
	t.Fatal(out.String())
}
