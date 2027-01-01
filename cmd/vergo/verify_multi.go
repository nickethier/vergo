package main

import (
	"context"
	"encoding/json"
	"errors"
	"fmt"
	"io"
	"io/fs"
	"os"
	"os/exec"
	"path"
	"path/filepath"
	"regexp"
	"runtime"
	"runtime/debug"
	"slices"
	"strings"
	"time"

	"github.com/nickethier/vergo/internal/evidence"
	"github.com/nickethier/vergo/internal/gotarget"
	"github.com/nickethier/vergo/internal/manifest"
	"github.com/nickethier/vergo/pkg/itf"
	"github.com/nickethier/vergo/pkg/shared/conformance"
	"github.com/nickethier/vergo/pkg/shared/quint"
)

const (
	engineQuint       = "quint"
	engineConformance = "go-conformance"
	// Bound each external tool invocation so a hung solver or test cannot hang verify.
	multiEngineTimeout = 20 * time.Minute
	defaultSamples     = 1000
	defaultSimSteps    = 20
	defaultBMCSteps    = 5
)

func isLeanEngine(engine string) bool { return engine == "" || engine == "lean" }

// passingStatus reports whether status is the successful outcome of engine.
func passingStatus(engine, status string) bool {
	switch engine {
	case engineQuint:
		return status == "simulated" || status == "checked_bounded"
	case engineConformance:
		return status == "conformance_passed"
	}
	return status == "model_proved"
}

// claimTier names the strength of evidence a passing status provides.
func claimTier(engine, status string) string {
	switch {
	case !passingStatus(engine, status):
		return ""
	case isLeanEngine(engine):
		return "proved_unbounded"
	}
	return status
}

// passes is the success condition for one check: current, completed, and the
// engine's own passing status.
func (c verificationCheck) passes() bool {
	return c.Freshness == "fresh" && c.Completed && passingStatus(c.Engine, c.Status)
}

func (c *verificationCheck) settleClaimTier() {
	if c.passes() {
		c.ClaimTier = claimTier(c.Engine, c.Status)
	}
}

// checkPlatforms selects the platforms a target is checked on. Lean proofs are
// per declared platform; Quint is platform independent; conformance tests run
// on the host that executes them.
func checkPlatforms(file *manifest.File, t manifest.Target) []string {
	switch t.Engine {
	case engineQuint:
		return []string{"any"}
	case engineConformance:
		return []string{runtime.GOOS + "/" + runtime.GOARCH}
	}
	if t.Platforms != nil {
		return t.Platforms
	}
	return file.Platforms
}

func (p *plannedCheck) run(root string) {
	switch p.target.Engine {
	case engineQuint:
		p.runQuint(root)
	case engineConformance:
		p.runConformance(root)
	default:
		p.runLean(root)
	}
}

// recheckInputs recollects the engine's own inputs before comparing them.
// Eligibility and the contents of the report are checked separately.
func (p *plannedCheck) recheckInputs(root string) bool {
	current, pkg, _, err := p.recollect(root)
	return p.check.matchInputs(root, current, pkg, err)
}

func (p *plannedCheck) recheck(root string) {
	c := &p.check
	if c.Inputs == nil || !p.recheckInputs(root) {
		return
	}
	if !p.target.IsPlatformSpecific() {
		c.Freshness = "fresh"
		p.markEvidence()
		return
	}
	if c.Status == "missing_results" {
		return
	}
	c.Freshness = "fresh"
	if c.Status == "model_proved" {
		c.Translation, c.Property = "translation_validated", "model_proved"
	}
}

// markEvidence records the claim of a fresh, passing non-Lean check.
func (p *plannedCheck) markEvidence() {
	if c := &p.check; passingStatus(p.target.Engine, c.Status) {
		c.Translation, c.Property = "not_applicable", c.Status
	}
}

// statusMulti validates the report of a stored non-Lean receipt.
func (p *plannedCheck) statusMulti(root string, prior verificationCheck) {
	c := &p.check
	if passingStatus(p.target.Engine, prior.Status) {
		if prior.Freshness != "fresh" || prior.Eligibility != "eligible" || prior.ErrorCode != "" || prior.Error != "" || !p.validReport(root) {
			c.fail("invalid_receipt", "receipt lacks a complete report for these inputs", "unknown")
			return
		}
		p.markEvidence()
	}
}

func (p *plannedCheck) recollect(root string) (*verificationInputs, string, string, error) {
	if p.target.IsPlatformSpecific() {
		return p.collect(root)
	}
	prior, priorReport := p.check.Inputs, p.check.Report
	if p.target.Engine == engineQuint {
		in, _, code, err := p.collectQuint(root)
		if err == nil && len(p.target.BMCObservations) > 0 {
			collectWitnesses(root, in, priorReport)
		}
		return in, "", code, err
	}
	return p.collectConformance(root, prior, priorReport)
}

func (p *plannedCheck) validReport(root string) bool {
	if p.target.Engine == engineQuint {
		return p.validQuintReport()
	}
	return p.validConformanceReport(root)
}

// baseInputs fingerprints the target declaration and this verifier binary.
func (p *plannedCheck) baseInputs() (*verificationInputs, string, error) {
	data, err := json.Marshal(p.target)
	if err != nil {
		return nil, "target_error", err
	}
	in := &verificationInputs{TargetSHA256: digest(data), Files: make(map[string]string), Verifier: verifierVersion()}
	verifier, err := os.Executable()
	if err == nil {
		in.VerifierSHA256, err = hashRegularFile(verifier)
	}
	if err != nil {
		return nil, "verifier_unknown", fmt.Errorf("cannot fingerprint Vergo executable: %w", err)
	}
	return in, "", nil
}

func resolveQuint() (*quint.Runner, string, string, error) {
	runner, err := quint.Resolve()
	if err != nil {
		return nil, "", "tool_missing", err
	}
	ctx, cancel := context.WithTimeout(context.Background(), 30*time.Second)
	defer cancel()
	version, err := runner.Version(ctx)
	if err != nil {
		return nil, "", "toolchain_error", err
	}
	return runner, version, "", nil
}

// resolveBounded finds the engine for bounded checks. The version is empty for
// Apalache, which Quint brings along.
func resolveBounded(backend string, r *quint.Runner) (quint.BoundedChecker, string, string, error) {
	if backend == quint.BackendApalache {
		return r, "", "", nil
	}
	g, err := quint.ResolveGoint()
	if err != nil {
		return nil, "", "tool_missing", err
	}
	ctx, cancel := context.WithTimeout(context.Background(), 30*time.Second)
	defer cancel()
	version, err := g.Version(ctx)
	if err != nil {
		return nil, "", "toolchain_error", err
	}
	return g, version, "", nil
}

// outsideModule is the error for an import that other checkouts may not have.
type outsideModule struct{ file string }

func (e *outsideModule) Error() string {
	return fmt.Sprintf("the model imports %s, which is outside the Go module", e.file)
}

// specClosureFiles hashes a module-relative Quint spec and every local module
// it imports, keyed by module-relative slash path. Imports may not leave the module.
func specClosureFiles(root, specRel string) (string, map[string]string, error) {
	sum, byName, err := quint.SpecClosureSHA256(filepath.Join(root, filepath.FromSlash(specRel)))
	if err != nil {
		return "", nil, err
	}
	realRoot, err := filepath.EvalSymlinks(root)
	if err != nil {
		return "", nil, err
	}
	files := make(map[string]string, len(byName))
	for name, h := range byName {
		key := path.Join(path.Dir(specRel), name)
		if !filepath.IsLocal(filepath.FromSlash(key)) {
			return "", nil, &outsideModule{key}
		}
		real, err := filepath.EvalSymlinks(filepath.Join(root, filepath.FromSlash(key)))
		if err != nil {
			return "", nil, err
		}
		if rel, err := filepath.Rel(realRoot, real); err != nil || !filepath.IsLocal(rel) {
			return "", nil, &outsideModule{key}
		}
		files[key] = h
	}
	return sum, files, nil
}

func clip(s string, n int) string {
	if len(s) <= n {
		return s
	}
	return "..." + s[len(s)-n:]
}

// ---- Quint ----

type quintReport struct {
	Counterexample  *quint.Counterexample `json:"counterexample,omitempty"`
	Domain          string                `json:"domain"`
	Status          string                `json:"status"`
	Mode            string                `json:"mode"`
	Module          string                `json:"module,omitempty"`
	Invariant       string                `json:"invariant"`
	Seed            string                `json:"seed,omitempty"`
	QuintVersion    string                `json:"quint_version"`
	GointVersion    string                `json:"goint_version,omitempty"`
	SpecSHA256      string                `json:"spec_sha256"`
	Simulation      *quintSimulation      `json:"simulation,omitempty"`
	Observations    []quintObservation    `json:"observations,omitempty"`
	BMCObservations []boundedObservation  `json:"bmc_observations,omitempty"`
	BMC             *quintBMC             `json:"bmc,omitempty"`
	TrustBoundary   string                `json:"trust_boundary"`
}

type quintSimulation struct {
	Status     string `json:"status"`
	Samples    int    `json:"samples"`
	MaxSteps   int    `json:"max_steps"`
	Seed       string `json:"seed"`
	DurationMS int64  `json:"duration_ms"`
}

type quintObservation struct {
	Name    string `json:"name"`
	Reached bool   `json:"reached"`
}

type quintBMC struct {
	Status     string `json:"status"`
	Backend    string `json:"backend"`
	MaxSteps   int    `json:"max_steps"`
	DurationMS int64  `json:"duration_ms"`
}

// quintEngines has the programs for one target. Bounded is nil if it has no
// bounded check.
type quintEngines struct {
	*quint.Runner
	bounded quint.BoundedChecker
}

func (p *plannedCheck) collectQuint(root string) (*verificationInputs, *quintEngines, string, error) {
	runner, version, code, err := resolveQuint()
	if err != nil {
		return nil, nil, code, err
	}
	engines, gointVersion := &quintEngines{Runner: runner}, ""
	if t := p.quintPlan(); t.BMCMaxSteps > 0 {
		engines.bounded, gointVersion, code, err = resolveBounded(t.BMCBackend, runner)
		if err != nil {
			return nil, nil, code, err
		}
	}
	in, code, err := p.baseInputs()
	if err != nil {
		return nil, nil, code, err
	}
	in.QuintVersion, in.GointVersion = version, gointVersion
	in.SpecSHA256, in.Files, err = specClosureFiles(root, p.target.Spec)
	if err != nil {
		return nil, nil, "input_error", fmt.Errorf("read %s: %w", p.target.Spec, err)
	}
	return in, engines, "", nil
}

func (p *plannedCheck) runQuint(root string) {
	c := &p.check
	in, engines, code, err := p.collectQuint(root)
	if err != nil {
		c.fail(code, relativeDiagnostic(root, err.Error()), "unknown")
		return
	}
	c.Inputs = in
	ctx, cancel := context.WithTimeout(context.Background(), multiEngineTimeout)
	defer cancel()
	t := p.quintPlan()
	rep := quintReport{
		Domain: "quint_specification", Mode: t.Mode, Module: t.Module, Invariant: t.Invariant,
		QuintVersion: in.QuintVersion, GointVersion: in.GointVersion, SpecSHA256: in.SpecSHA256,
	}
	status, message := p.execQuint(ctx, engines, root, t, &rep)
	in.ArtifactsSHA256 = witnessDigest(rep.BMCObservations)
	rep.Status = status
	rep.TrustBoundary = quintTrustBoundary(t.Mode, &rep)
	if raw, err := json.Marshal(rep); err == nil {
		c.Report = raw
	}
	if !passingStatus(engineQuint, status) {
		// A refuted invariant or vacuous spec is a completed, authoritative result.
		c.Completed = status == "refuted" || status == "vacuous_spec"
		c.fail(status, relativeDiagnostic(root, clip(message, maxExplained)), "unknown")
		return
	}
	c.Completed, c.Eligibility, c.Status = true, "eligible", status
}

// execQuint runs the configured Quint checks and returns the outcome status:
// simulated, checked_bounded, refuted, vacuous_spec, quint_error or timeout.
func (p *plannedCheck) execQuint(ctx context.Context, r *quintEngines, root string, t quintPlan, rep *quintReport) (string, string) {
	spec := filepath.Join(root, filepath.FromSlash(t.Spec))
	refuted := func(msg string, failure *quint.ModelFailure) (string, string) {
		var err error
		if failure != nil {
			if steps := modelSteps(failure.ITF); steps != "" {
				msg = steps + "\n\n" + msg
			}
		}
		rep.Counterexample, err = quint.SaveCounterexample(root, t.Spec, t.Module, t.Invariant, rep.SpecSHA256, rep.QuintVersion, failure)
		if err != nil {
			return "refuted", msg + "\ncould not save counterexample: " + err.Error()
		}
		return "refuted", msg + "\n\nSaved to " + rep.Counterexample.Path + "\nRun it again: " + rep.Counterexample.Rerun
	}
	fail := func(err error) (string, string) {
		if errors.Is(err, context.DeadlineExceeded) {
			return "timeout", err.Error()
		}
		return "quint_error", err.Error()
	}
	if err := r.Typecheck(ctx, spec); err != nil {
		return fail(err)
	}
	if t.Samples > 0 {
		samples, steps := t.Samples, t.MaxSteps
		sim, err := r.Simulate(ctx, quint.SimOpts{Spec: spec, Main: t.Module, Invariant: t.Invariant, Samples: samples, MaxSteps: steps, Seed: t.Seed, NameSteps: true})
		if err != nil {
			return fail(err)
		}
		rep.Simulation = &quintSimulation{sim.Status, samples, steps, sim.Seed, sim.Duration.Milliseconds()}
		rep.Seed = sim.Seed
		if sim.Status != "simulated" {
			return refuted(invariantAdvice(t.Invariant), sim.Failure)
		}
		if sim.Longest == 0 {
			return "vacuous_spec", quint.NoSteps
		}
		if len(t.Observations) > 0 {
			seed := t.Seed
			if seed == "" {
				seed = sim.Seed
			}
			obs, err := r.CheckObservations(ctx, spec, t.Module, t.Observations, samples, steps, seed)
			if err != nil {
				return fail(err)
			}
			var missed []string
			for _, o := range obs {
				rep.Observations = append(rep.Observations, quintObservation{o.Name, o.Reached})
				if !o.Reached {
					missed = append(missed, o.Name)
				}
			}
			if len(missed) > 0 {
				return "vacuous_spec", fmt.Sprintf("observation(s) never reached, so the invariant may hold vacuously: %s", strings.Join(missed, ", "))
			}
		}
	}
	if t.BMCMaxSteps > 0 {
		steps := t.BMCMaxSteps
		opts := quint.BMCOpts{Spec: spec, Main: t.Module, Invariant: t.Invariant, MaxSteps: steps, RequireSelectors: len(t.BMCObservations) > 0}
		bmc, err := r.bounded.VerifyBMC(ctx, opts)
		if err != nil {
			return fail(err)
		}
		rep.BMC = &quintBMC{bmc.Status, t.BMCBackend, steps, bmc.Duration.Milliseconds()}
		if bmc.Status != "checked_bounded" {
			return refuted(invariantAdvice(t.Invariant), bmc.Failure)
		}
		if bmc.Stuck {
			return "vacuous_spec", quint.StuckModel
		}
		if err := p.searchWitnesses(ctx, r.bounded, t.BMCBackend, root, opts, t.BMCObservations, rep); err != nil {
			return fail(err)
		}
		var missed []string
		for _, goal := range rep.BMCObservations {
			if !goal.Reached {
				missed = append(missed, goal.Name)
			}
		}
		if len(missed) > 0 {
			return "vacuous_spec", fmt.Sprintf("required bounded observation(s) not reached within %d steps: %s", steps, strings.Join(missed, ", "))
		}
		return "checked_bounded", ""
	}
	return "simulated", ""
}

func invariantAdvice(invariant string) string {
	return fmt.Sprintf("The invariant %s must be true in every state. Fix the model, or the invariant if this state is fine.", invariant)
}

// refutedText is what vergo model says about a broken invariant.
func refutedText(invariant string, failure *quint.ModelFailure, saved *quint.Counterexample) string {
	return fmt.Sprintf("the model breaks its own invariant\n\n%s\n\n%s\n\nSaved to %s\nRun it again: %s", modelSteps(failure.ITF), invariantAdvice(invariant), saved.Path, saved.Rerun)
}

// modelSteps shows how a model reached a state that breaks its invariant.
func modelSteps(trace []byte) string {
	tr, err := itf.Parse(trace)
	if err != nil || len(tr.States) == 0 {
		return ""
	}
	return conformance.FormatTimeline(conformance.Timeline(tr, len(tr.States)-1), "the invariant is false here")
}

func quintTrustBoundary(mode string, rep *quintReport) string {
	const spec = "This checks the model, not the Go code. "
	switch {
	case rep.BMC != nil && rep.Simulation != nil:
		return spec + fmt.Sprintf("It tried random runs, and every run of up to %d steps. Longer runs can still fail.", rep.BMC.MaxSteps)
	case rep.BMC != nil:
		return spec + fmt.Sprintf("It covers every run of up to %d steps. Longer runs can still fail.", rep.BMC.MaxSteps)
	}
	return spec + "It tried random runs, which is a test and not a proof."
}

// validQuintReport re-derives the pass decision from the stored report so an
// edited receipt cannot claim more than the recorded checks established.
func (p *plannedCheck) validQuintReport() bool {
	c, t := p.check, p.quintPlan()
	var rep quintReport
	if c.Inputs == nil || !c.Completed || conformance.DecodeGenerated(c.Report, &rep) != nil ||
		rep.Status != c.Status || rep.Mode != t.Mode || rep.Counterexample != nil || rep.Module != t.Module || rep.Invariant != t.Invariant ||
		rep.QuintVersion != c.Inputs.QuintVersion || rep.GointVersion != c.Inputs.GointVersion || rep.SpecSHA256 == "" || rep.SpecSHA256 != c.Inputs.SpecSHA256 ||
		rep.Domain != "quint_specification" || rep.TrustBoundary != quintTrustBoundary(rep.Mode, &rep) {
		return false
	}
	wantSim, wantBMC := t.Samples > 0, t.BMCMaxSteps > 0
	if wantSim != (rep.Simulation != nil) || wantBMC != (rep.BMC != nil) {
		return false
	}
	if sim := rep.Simulation; sim != nil {
		if sim.Status != "simulated" || sim.Samples != t.Samples ||
			sim.MaxSteps != t.MaxSteps || sim.Seed == "" ||
			sim.Seed != rep.Seed || (t.Seed != "" && sim.Seed != t.Seed) {
			return false
		}
	}
	if (rep.GointVersion != "") != (t.BMCBackend == quint.BackendGoint) {
		return false
	}
	if bmc := rep.BMC; bmc != nil && (bmc.Status != "checked_bounded" || bmc.Backend != t.BMCBackend ||
		bmc.MaxSteps != t.BMCMaxSteps) {
		return false
	}
	if !validWitnesses(t, c.Inputs, rep.BMCObservations) || len(rep.Observations) != len(t.Observations) {
		return false
	}
	for i, o := range rep.Observations {
		if !o.Reached || o.Name != t.Observations[i] {
			return false
		}
	}
	return rep.Status == map[bool]string{true: "checked_bounded", false: "simulated"}[wantBMC]
}

// ---- Go conformance ----

const conformanceTrustBoundary = "This is a test, not a proof. It covers only the runs that it tried."

type conformanceReport struct {
	Domain        string                 `json:"domain"`
	Status        string                 `json:"status"`
	Package       string                 `json:"package"`
	Tests         []string               `json:"tests"`
	Race          bool                   `json:"race"`
	QuintVersion  string                 `json:"quint_version,omitempty"`
	Artifacts     []conformance.Artifact `json:"artifacts"`
	TrustBoundary string                 `json:"trust_boundary"`
}

func (p *plannedCheck) collectConformance(root string, prior *verificationInputs, priorReport json.RawMessage) (*verificationInputs, string, string, error) {
	in, pkg, code, err := p.collectGoInputs(root, prior, priorReport)
	if err != nil {
		return nil, pkg, code, err
	}
	if p.target.QuintRequired() || (prior != nil && prior.QuintVersion != "") {
		_, in.QuintVersion, code, err = resolveQuint()
		if err != nil {
			return nil, pkg, code, err
		}
	}
	return in, pkg, "", nil
}

// collectGoInputs also supports diagnostic inspection without resolving Quint.
func (p *plannedCheck) collectGoInputs(root string, prior *verificationInputs, priorReport json.RawMessage) (*verificationInputs, string, string, error) {
	t := p.target
	if _, err := exec.LookPath("go"); err != nil {
		return nil, "", "tool_missing", errors.New("Go executable is unavailable; install the module's Go toolchain and rerun vergo doctor")
	}
	build, err := evidence.CollectTestFor(root, t.Package, t.RaceEnabled(), p.platform())
	if err != nil {
		if t.RaceEnabled() && cgoDisabled(root, p.platform()) {
			err = errors.New("the race detector needs a C compiler such as gcc, and cgo turned on. Install one, or add race: false to this target in vergo.yaml if the code runs no goroutines")
		}
		return nil, "", "build_error", err
	}
	if len(build.Targets) != 1 || build.GOOS+"/"+build.GOARCH != p.check.Platform {
		return nil, "", "build_error", errors.New("expected one Go package for the host platform")
	}
	pkg := build.Targets[0]
	in, code, err := p.baseInputs()
	if err != nil {
		return nil, pkg, code, err
	}
	in.BuildSHA256, in.GoVersion = build.Digest, build.GoVersion
	moduleRoot, err := os.OpenRoot(root)
	if err != nil {
		return nil, pkg, "input_error", err
	}
	defer moduleRoot.Close()
	// evidence.Collect covers non-test sources. The conformance claim also
	// depends on the tests and their data, so fingerprint those here.
	tests, dir, err := conformanceTestFilesFor(root, t.Package, p.platform())
	p.testDir = dir
	if err != nil {
		return nil, pkg, "build_error", err
	}
	if len(priorReport) > 0 {
		var rep conformanceReport
		if json.Unmarshal(priorReport, &rep) == nil {
			in.ArtifactsSHA256 = artifactDigest(rep.Artifacts)
			for _, a := range rep.Artifacts {
				for td := range a.TraceDirs {
					extra, err := p.conformanceTraceDirFiles(root, td)
					if err != nil {
						return nil, pkg, "input_error", err
					}
					tests = append(tests, extra...)
				}
			}
		}
	}
	if prior != nil {
		for name := range prior.Files {
			tests = append(tests, name)
		}
	}
	for _, name := range tests {
		if _, done := in.Files[name]; done {
			continue
		}
		sum, err := hashRootFile(moduleRoot, filepath.FromSlash(name))
		if err != nil && prior == nil {
			return nil, pkg, "input_error", fmt.Errorf("read %s: %w", name, err)
		}
		// A recorded input that vanished must still make the fingerprint differ.
		in.Files[name] = sum
	}
	return in, pkg, "", nil
}

// conformanceTestFiles lists the package's test sources and testdata as
// module-relative slash paths.
func conformanceTestFiles(root, pattern string) ([]string, string, error) {
	return conformanceTestFilesFor(root, pattern, "")
}
func conformanceTestFilesFor(root, pattern string, platform gotarget.Platform) ([]string, string, error) {
	cmd := exec.Command("go", "list", "-json=Dir,TestGoFiles,XTestGoFiles,TestEmbedFiles,XTestEmbedFiles", pattern)
	cmd.Env = platform.Environ()
	cmd.Dir = root
	out, err := cmd.Output()
	if err != nil {
		return nil, "", fmt.Errorf("go list test files failed (%v)", err)
	}
	var listed struct {
		Dir                                                        string
		TestGoFiles, XTestGoFiles, TestEmbedFiles, XTestEmbedFiles []string
	}
	if err := json.Unmarshal(out, &listed); err != nil {
		return nil, "", err
	}
	realRoot, err := filepath.EvalSymlinks(root)
	if err != nil {
		return nil, "", err
	}
	dir, err := filepath.EvalSymlinks(listed.Dir)
	if err != nil {
		return nil, "", err
	}
	rel, err := filepath.Rel(realRoot, dir)
	if err != nil || !filepath.IsLocal(rel) && rel != "." {
		return nil, "", errors.New("conformance package is outside the module")
	}
	var names []string
	for _, group := range [][]string{listed.TestGoFiles, listed.XTestGoFiles, listed.TestEmbedFiles, listed.XTestEmbedFiles} {
		for _, name := range group {
			names = append(names, path.Join(filepath.ToSlash(rel), filepath.ToSlash(name)))
		}
	}
	testdata := filepath.Join(dir, "testdata")
	if info, err := os.Lstat(testdata); err == nil {
		if !info.IsDir() {
			return nil, "", errors.New("testdata must be a regular directory, not a symlink")
		}
		err = filepath.WalkDir(testdata, func(p string, d fs.DirEntry, err error) error {
			if err != nil {
				return err
			}
			if d.IsDir() {
				return nil
			}
			if !d.Type().IsRegular() {
				return fmt.Errorf("non-regular entry under testdata is unsupported: %s", d.Name())
			}
			r, err := filepath.Rel(dir, p)
			if err != nil {
				return err
			}
			names = append(names, path.Join(filepath.ToSlash(rel), filepath.ToSlash(r)))
			return nil
		})
		if err != nil {
			return nil, "", err
		}
	} else if !errors.Is(err, os.ErrNotExist) {
		return nil, "", err
	}
	slices.Sort(names)
	return slices.Compact(names), filepath.Join(root, rel), nil
}

// cgoDisabled is also true if Go found no C compiler.
func cgoDisabled(root string, platform gotarget.Platform) bool {
	cmd := exec.Command("go", "env", "CGO_ENABLED")
	cmd.Env = platform.Environ()
	cmd.Dir = root
	out, err := cmd.Output()
	return err == nil && strings.TrimSpace(string(out)) == "0"
}

func (p *plannedCheck) runConformance(root string) {
	c, t := &p.check, p.target
	in, pkg, code, err := p.collectConformance(root, nil, nil)
	if pkg != "" {
		c.Package = pkg
	}
	if err != nil {
		c.fail(code, relativeDiagnostic(root, err.Error()), "unknown")
		return
	}
	c.Inputs = in
	artifactDir, err := os.MkdirTemp("", "vergo-conformance-")
	if err != nil {
		c.fail("input_error", err.Error(), "unknown")
		return
	}
	defer os.RemoveAll(artifactDir)
	ctx, cancel := context.WithTimeout(context.Background(), multiEngineTimeout)
	defer cancel()
	args := []string{"test", "-count=1"}
	if t.RaceEnabled() {
		args = append(args, "-race")
	}
	args = append(args, "-run", "^"+strings.Join(t.Tests, "$|^")+"$", t.Package)
	cmd := exec.CommandContext(ctx, "go", args...)
	cmd.Dir, cmd.WaitDelay = root, 5*time.Second
	cmd.Env = slices.DeleteFunc(p.platform().Environ(), func(kv string) bool {
		return strings.HasPrefix(kv, conformance.EnvTarget+"=") || strings.HasPrefix(kv, conformance.EnvArtifactDir+"=") || strings.HasPrefix(kv, "VERGO_REQUIRE_QUINT=") ||
			strings.HasPrefix(kv, conformance.ReplayEnv+"=") || strings.HasPrefix(kv, "VERGO_MBT_RESULT=") ||
			strings.HasPrefix(kv, "VERGO_MBT_TEST=")
	})
	cmd.Env = append(cmd.Env, conformance.EnvTarget+"="+t.Name, conformance.EnvArtifactDir+"="+artifactDir)
	if t.QuintRequired() {
		cmd.Env = append(cmd.Env, "VERGO_REQUIRE_QUINT=1")
	}
	output, runErr := cmd.CombinedOutput()
	if ctx.Err() != nil {
		runErr = ctx.Err()
	}
	artifacts, readErr := conformance.ReadDir(artifactDir)
	rep := conformanceReport{
		Domain: "go_conformance", Package: t.Package, Tests: t.Tests, Race: t.RaceEnabled(),
		Artifacts: artifacts, QuintVersion: in.QuintVersion,
		TrustBoundary: conformanceTrustBoundary,
	}
	if rep.Artifacts == nil {
		rep.Artifacts = []conformance.Artifact{}
	}
	status, message := p.conformanceOutcome(root, in, &rep, runErr, readErr, output)
	rep.Status = status
	if raw, err := json.Marshal(rep); err == nil {
		c.Report = raw
	}
	if status != "conformance_passed" {
		if readErr == nil {
			message += replayHint(t, rep.Artifacts)
		}
		// A test that compared nothing, or whose report is unreadable, may use
		// another version of the library.
		if len(rep.Artifacts) == 0 && status != "timeout" {
			info, ok := debug.ReadBuildInfo()
			message += libraryHint(root, string(output), info, ok)
		}
		c.Completed = readErr == nil && status != "timeout" && status != "input_error" && status != "inputs_changed"
		c.fail(status, relativeDiagnostic(root, clip(message, maxExplained)), "unknown")
		return
	}
	c.Completed, c.Eligibility, c.Status = true, "eligible", status
}

// maxExplained leaves room for the steps of a long trace.
const maxExplained = 60000

var automaticFailure = regexp.MustCompile(`^\.vergo/failures/(mbt|shrunk)-[a-zA-Z0-9]+\.itf\.json$`)

// Only display a command for an auto-generated path and an exact manifest
// test. Subtest names and user-supplied paths can contain shell operators.
func replayHint(t manifest.Target, artifacts []conformance.Artifact) string {
	for _, a := range artifacts {
		if a.Kind != "mbt" || a.Status == "conformance_passed" {
			continue
		}
		name := filepath.ToSlash(a.FailurePath)
		if automaticFailure.MatchString(name) && slices.Contains(t.Tests, a.Test) {
			replay := replayCommand(t.Name, a.Test, name)
			hint := "\n\nRun these steps again: " + replay
			if n := len(a.Timeline); n > 0 && a.Timeline[n-1].Step > longRun {
				hint += "\nLook for fewer steps that fail in the same way: " + strings.Replace(replay, "vergo replay ", "vergo shrink ", 1)
			}
			if a.RegressionsDir != "" {
				hint += keepHint(replay, name)
			}
			return hint
		}
	}
	return ""
}

// longRun is how many steps a failure can have before vergo verify suggests
// vergo shrink.
const longRun = 8

// keepHint says how to keep the steps of a replay command as a test.
func keepHint(replay, path string) string {
	args, ok := strings.CutPrefix(replay, "vergo replay ")
	if !ok || !automaticFailure.MatchString(path) {
		return ""
	}
	return "\nAfter the fix, keep them as a test: vergo regress add " + strings.TrimSuffix(args, path) + "-expect itf " + path
}

// explainedFailure shows the failures that the tests recorded, and what else
// go test printed. It is empty if a test failed without a record.
func explainedFailure(artifacts []conformance.Artifact, output []byte) string {
	var parts []string
	recorded := map[string]bool{}
	for _, a := range artifacts {
		if a.Failure == nil {
			continue
		}
		recorded[a.Test] = true
		text := a.Failure.Text(a.Timeline)
		parts = append(parts, text)
	}
	if len(parts) == 0 {
		return ""
	}
	if len(parts) > 1 {
		i := 0
		for _, a := range artifacts {
			if a.Failure != nil {
				parts[i] = a.Test + ": " + a.Failure.Headline() + "\n\n" + parts[i]
				i++
			}
		}
	}
	if rest := otherOutput(recorded, string(output)); rest != "" {
		parts = append(parts, "go test also printed:\n"+testOutput(rest))
	}
	return strings.Join(parts, "\n\n")
}

// otherOutput drops the lines of go test that only say that recorded tests
// failed.
func otherOutput(recorded map[string]bool, output string) string {
	var rest []string
	for line := range strings.SplitSeq(output, "\n") {
		text := strings.TrimSpace(line)
		if name, ok := strings.CutPrefix(text, "--- FAIL: "); ok {
			name, _, _ = strings.Cut(name, " ")
			known := false
			for test := range recorded {
				known = known || test == name || strings.HasPrefix(test, name+"/")
			}
			if known {
				continue
			}
		}
		if text == "" || text == "FAIL" || strings.HasPrefix(text, "FAIL\t") || strings.HasPrefix(text, "exit status ") || strings.HasSuffix(text, ": "+conformance.Recorded) {
			continue
		}
		rest = append(rest, line)
	}
	return strings.Join(rest, "\n")
}

// Bind the complete emitted artifact set, including gate names and trace
// directory membership that cannot be inferred from a target declaration.
// This detects inconsistent edits, not forgery of an entire local receipt.
func artifactDigest(artifacts []conformance.Artifact) string {
	data, _ := json.Marshal(artifacts) // Artifact contains only JSON primitives.
	return digest(data)
}

// conformanceOutcome applies the fail-closed rules and binds conformance specs
// and the Quint version to the receipt inputs.
func (p *plannedCheck) conformanceOutcome(root string, in *verificationInputs, rep *conformanceReport, runErr, readErr error, output []byte) (string, string) {
	t := p.target
	in.ArtifactsSHA256 = artifactDigest(rep.Artifacts)
	// Record every spec the tests used so editing one invalidates the receipt.
	var inputErr, changed error
	versions := map[string]bool{}
	moduleRoot, err := os.OpenRoot(root)
	if err != nil {
		return "input_error", err.Error()
	}
	defer moduleRoot.Close()
	for _, a := range rep.Artifacts {
		if a.QuintVersion != "" {
			versions[a.QuintVersion] = true
		}
		for td, replayed := range a.TraceDirs {
			files, err := p.conformanceTraceDirFiles(root, td)
			if err != nil {
				inputErr = errors.Join(inputErr, fmt.Errorf("conformance trace dir %q: %w", td, err))
				continue
			}
			currentMembers := make([]string, 0, len(files))
			for _, name := range files {
				currentMembers = append(currentMembers, path.Base(name))
				sum, err := hashRootFile(moduleRoot, filepath.FromSlash(name))
				if err != nil {
					inputErr = errors.Join(inputErr, fmt.Errorf("read conformance trace %q: %w", name, err))
					continue
				}
				in.Files[name] = sum
			}
			replayedSorted := slices.Clone(replayed)
			slices.Sort(replayedSorted)
			slices.Sort(currentMembers)
			if !slices.Equal(replayedSorted, currentMembers) {
				changed = errors.Join(changed, fmt.Errorf("conformance trace dir %q membership changed during test run (replayed %v, now %v)", td, replayedSorted, currentMembers))
			}
		}
		annotated := 0
		saved := make(map[string]string)
		for tf, replayedSHA := range a.TraceFiles {
			rel, err := p.moduleRelativeSpec(root, tf)
			if err != nil {
				inputErr = errors.Join(inputErr, fmt.Errorf("conformance trace %q: %w", tf, err))
				continue
			}
			var sum string
			var data []byte
			if a.Kind == "mbt" {
				data, err = readSavedCase(moduleRoot, filepath.FromSlash(rel))
				sum = digest(data)
			} else {
				sum, err = hashRootFile(moduleRoot, filepath.FromSlash(rel))
			}
			if err != nil {
				if errors.Is(err, os.ErrNotExist) {
					changed = errors.Join(changed, fmt.Errorf("conformance trace %q vanished after replay", tf))
				} else {
					inputErr = errors.Join(inputErr, fmt.Errorf("read conformance trace %q: %w", rel, err))
				}
				continue
			}
			if replayedSHA == "" || sum != replayedSHA {
				changed = errors.Join(changed, fmt.Errorf("conformance trace %q changed after replay", tf))
			} else if a.Kind == "mbt" {
				tr, err := itf.Parse(data)
				if err != nil || len(tr.States) == 0 {
					inputErr = errors.Join(inputErr, fmt.Errorf("invalid saved ITF %q", tf))
					continue
				}
				execution := tr.ExecutionSHA256()
				if first, exists := saved[execution]; exists {
					inputErr = errors.Join(inputErr, fmt.Errorf("duplicate saved cases %q and %q", first, tf))
				}
				saved[execution] = tf
				binding, err := conformance.CheckBinding(tr, conformance.ReplayResult{Target: t.Name, Test: a.Test, Module: a.Module, Invariant: a.Invariant, Observe: a.Observe, SpecSHA256: a.SpecSHA256})
				if err != nil {
					inputErr = errors.Join(inputErr, fmt.Errorf("saved trace %q: %w", tf, err))
				} else if a.Sources[tf] != conformance.NewSavedSource(execution, binding) {
					inputErr = errors.Join(inputErr, fmt.Errorf("saved trace %q: inconsistent provenance", tf))
				} else if binding != nil {
					annotated++
				}
			}
			in.Files[rel] = sum
		}
		if a.Kind == "mbt" && changed == nil && annotated != a.AnnotatedTraces {
			inputErr = errors.Join(inputErr, errors.New("inconsistent saved annotation count"))
		}
		if a.Spec == "" {
			continue
		}
		specRel, err := p.moduleRelativeSpec(root, a.Spec)
		var sum string
		var files map[string]string
		if err == nil {
			sum, files, err = specClosureFiles(root, specRel)
		}
		if err != nil {
			inputErr = errors.Join(inputErr, fmt.Errorf("conformance spec %q: %w", a.Spec, err))
			continue
		}
		if a.SpecSHA256 != sum {
			changed = errors.Join(changed, fmt.Errorf("conformance spec %q changed while its test ran", a.Spec))
		}
		for name, h := range files {
			in.Files[name] = h
		}
	}
	switch len(versions) {
	case 0:
	case 1:
		for v := range versions {
			if in.QuintVersion != "" && in.QuintVersion != v {
				return "quint_version_mismatch", fmt.Sprintf("tests used Quint %s but verify resolved %s", v, in.QuintVersion)
			}
			in.QuintVersion, rep.QuintVersion = v, v
		}
	default:
		return "quint_version_mismatch", "conformance artifacts record different Quint versions"
	}
	switch {
	case errors.Is(runErr, context.DeadlineExceeded):
		return "timeout", fmt.Sprintf("go test exceeded %s", multiEngineTimeout)
	case runErr != nil:
		if text := explainedFailure(rep.Artifacts, output); text != "" {
			return "conformance_failed", text
		}
		return "conformance_failed", fmt.Sprintf("go test failed: %v\n%s", runErr, testOutput(string(output)))
	case readErr != nil:
		return "conformance_error", readErr.Error()
	case inputErr != nil:
		return "input_error", inputErr.Error()
	case changed != nil:
		return "inputs_changed", changed.Error()
	case len(rep.Artifacts) == 0:
		return "no_conformance_artifacts", "go test passed but emitted no conformance artifacts; tests may have been skipped or do not use pkg/mbt or pkg/trace"
	}
	for _, a := range rep.Artifacts {
		if a.Status != "conformance_passed" {
			return "conformance_failed", fmt.Sprintf("%s %s: %s %s", a.Kind, a.Test, a.Status, a.Error)
		}
		if !consistentArtifact(a) {
			return "conformance_error", fmt.Sprintf("%s %s: incomplete or contradictory artifact", a.Kind, a.Test)
		}
	}
	if missing := uncoveredTests(t.Tests, rep.Artifacts); len(missing) > 0 {
		return "missing_conformance", fmt.Sprintf("no passing conformance artifact from: %s", strings.Join(missing, ", "))
	}
	if err := p.checkRelationships(root, rep.Artifacts); err != nil {
		return "relationship_mismatch", err.Error()
	}
	return "conformance_passed", ""
}

// conformanceTraceDirFiles returns all regular *.itf.json files under a
// package-relative saved trace directory as module-relative slash paths.
func (p *plannedCheck) conformanceTraceDirFiles(root, dir string) ([]string, error) {
	relDir, err := p.moduleRelativeSpec(root, dir)
	if err != nil {
		return nil, err
	}
	absDir := filepath.Join(root, filepath.FromSlash(relDir))
	info, err := os.Lstat(absDir)
	if err != nil {
		return nil, err
	}
	if !info.IsDir() {
		return nil, fmt.Errorf("%s must be a regular directory", relDir)
	}
	entries, err := os.ReadDir(absDir)
	if err != nil {
		return nil, err
	}
	var names []string
	for _, entry := range entries {
		if !strings.HasSuffix(entry.Name(), ".itf.json") {
			continue
		}
		if !entry.Type().IsRegular() {
			return nil, fmt.Errorf("non-regular trace entry %s/%s is unsupported", relDir, entry.Name())
		}
		names = append(names, path.Join(relDir, entry.Name()))
	}
	slices.Sort(names)
	return names, nil
}

// moduleRelativeSpec resolves an artifact's spec path (relative to the package
// directory, where go test runs) to a module-relative slash path.
func (p *plannedCheck) moduleRelativeSpec(root, spec string) (string, error) {
	if filepath.IsAbs(spec) {
		return "", errors.New("must be relative to the package directory")
	}
	if p.testDir == "" {
		return "", errors.New("unresolved conformance test directory")
	}
	rel, err := filepath.Rel(root, filepath.Join(p.testDir, spec))
	if err != nil || !filepath.IsLocal(rel) {
		return "", errors.New("is outside the Go module")
	}
	return filepath.ToSlash(rel), nil
}

// uncoveredTests returns tests with no passing artifact; subtests count for their parent.
func uncoveredTests(tests []string, artifacts []conformance.Artifact) []string {
	var missing []string
	for _, name := range tests {
		if !slices.ContainsFunc(artifacts, func(a conformance.Artifact) bool {
			return a.Status == "conformance_passed" && (a.Test == name || strings.HasPrefix(a.Test, name+"/"))
		}) {
			missing = append(missing, name)
		}
	}
	return missing
}

// Use the same bytes for provenance validation and freshness, even when
// the downstream module uses a previous version of the test library.
func readSavedCase(root *os.Root, path string) ([]byte, error) {
	info, err := root.Lstat(path)
	if err != nil {
		return nil, err
	}
	if !info.Mode().IsRegular() {
		return nil, fmt.Errorf("%s must be a regular file", path)
	}
	file, err := root.Open(path)
	if err != nil {
		return nil, err
	}
	defer file.Close()
	if actual, err := file.Stat(); err != nil || !os.SameFile(info, actual) {
		return nil, fmt.Errorf("%s changed while opening", path)
	}
	return io.ReadAll(file)
}

// Local orders are fixed. Balanced chain lengths maximize the multinomial
// count. Stop as soon as the upper bound reaches the reported order count.
func possibleOrders(ops, nodes, orders int) bool {
	total := 1
	for i := 1; i <= ops; i++ {
		total = total * i / ((i-1)/nodes + 1)
		if total >= orders {
			return true
		}
	}
	return false
}

var sha256Pattern = regexp.MustCompile(`^[0-9a-f]{64}$`)

func consistentArtifact(a conformance.Artifact) bool {
	if a.Version != 1 || a.Error != "" || a.FailurePath != "" || a.RegressionsDir != "" || a.Timeline != nil || (a.Spec == "") != (a.SpecSHA256 == "") {
		return false
	}
	if len(a.Witness) != 0 || len(a.Sources) != a.SavedTraces {
		return false
	}
	if a.Method == "causal_exhaustive" {
		if a.CausalLimits == nil || *a.CausalLimits != conformance.ExhaustiveLimits() {
			return false
		}
	} else if a.CausalLimits != nil {
		return false
	}
	if a.AnnotatedTraces < 0 || a.AnnotatedTraces > a.SavedTraces {
		return false
	}
	if a.Method != "causal_exhaustive" && (a.Orders != 0 || a.MaxOrders != 0 || a.Exhausted) {
		return false
	}
	if a.CausalSHA256 != "" && ((a.Method != "causal_monitor" && a.Method != "causal_exhaustive") || !sha256Pattern.MatchString(a.CausalSHA256)) {
		return false
	}
	switch a.Kind {
	case "trace":
		if a.Spec == "" || a.Module == "" || a.QuintVersion == "" || a.TracesRun != 0 || a.GeneratedTraces != 0 ||
			a.SavedTraces != 0 || a.UniqueTraces != 0 || a.PassedTraces != 0 || a.FailedTraces != 0 ||
			len(a.Coverage) != 0 || len(a.TraceDirs) != 0 || a.MaxSteps != 0 || a.MaxSamples != 0 || a.Invariant != "" || len(a.Observe) != 0 || a.Seed != "" {
			return false
		}
		switch a.Method {
		case "linearizability":
			// Exact validation can explicitly allow an empty history.
			return a.Nodes == 0 && a.Ops >= 0 && a.Segments >= 0 && a.Segments <= a.Ops &&
				a.MaxOverlap >= 0 && a.MaxOverlap <= a.Ops && (a.Ops == 0) == (a.Segments == 0) &&
				(a.Ops == 0) == (a.MaxOverlap == 0)
		case "causal_exhaustive":
			return a.MaxOverlap == 0 && a.Segments == 1 && a.Nodes > 0 && a.Nodes <= a.Ops && a.Ops <= 64 && a.Orders > 0 && a.Orders <= a.MaxOrders && a.MaxOrders <= 4096 && possibleOrders(a.Ops, a.Nodes, a.Orders) && a.Exhausted && a.CausalSHA256 != ""
		case "causal_monitor":
			return a.MaxOverlap == 0 && a.Segments == 1 && a.Nodes > 0 && a.Nodes <= a.Ops
		}
	case "mbt":
		if a.Method != "mbt" || a.Ops != 0 || a.Segments != 0 || a.Nodes != 0 || a.MaxOverlap != 0 ||
			a.TracesRun <= 0 || a.TracesRun != a.PassedTraces || a.FailedTraces != 0 ||
			a.SavedTraces != len(a.TraceFiles) || a.GeneratedTraces < 0 || a.GeneratedTraces != a.TracesRun-a.SavedTraces ||
			a.UniqueTraces <= 0 || a.UniqueTraces < a.SavedTraces || a.UniqueTraces > a.TracesRun {
			return false
		}
		if a.GeneratedTraces > 0 {
			if a.QuintVersion == "" || a.Spec == "" || a.Seed == "" || a.MaxSteps <= 0 || a.MaxSamples < a.GeneratedTraces {
				return false
			}
		} else if a.QuintVersion != "" || a.Seed != "" || a.MaxSteps != 0 || a.MaxSamples != 0 {
			return false
		}
		members := 0
		for dir, names := range a.TraceDirs {
			for _, name := range names {
				key := filepath.Join(dir, name)
				if a.TraceFiles[key] == "" || !a.Sources[key].Valid() {
					return false
				}
				members++
			}
		}
		if members != a.SavedTraces {
			return false
		}
		counts := map[string]int{"saved": a.SavedTraces, "generated": a.GeneratedTraces, "unique": a.UniqueTraces, "all": a.TracesRun}
		seen := map[string]bool{}
		for _, gate := range a.Coverage {
			if !gate.Passed || gate.Name == "" || seen[gate.Name] || gate.MinTraces <= 0 || gate.ReachedTraces < gate.MinTraces || gate.ReachedTraces > counts[gate.Scope] {
				return false
			}
			seen[gate.Name] = true
		}
		return true
	}
	return false
}

func (p *plannedCheck) validConformanceReport(root string) bool {
	c, t := p.check, p.target
	var rep conformanceReport
	if c.Inputs == nil || !c.Completed || conformance.DecodeGenerated(c.Report, &rep) != nil || rep.Status != c.Status ||
		rep.TrustBoundary != conformanceTrustBoundary || rep.Package != t.Package || !slices.Equal(rep.Tests, t.Tests) || rep.Race != t.RaceEnabled() ||
		rep.QuintVersion != c.Inputs.QuintVersion || len(rep.Artifacts) == 0 {
		return false
	}
	// Re-discover imports and replay inputs from the report. Merely hashing
	// prior.Files cannot detect a dropped dependency or a stale artifact hash.
	in := verificationInputs{QuintVersion: c.Inputs.QuintVersion, Files: make(map[string]string)}
	status, _ := p.conformanceOutcome(root, &in, &rep, nil, nil, nil)
	if rep.Domain != "go_conformance" || status != "conformance_passed" ||
		in.QuintVersion != c.Inputs.QuintVersion || in.ArtifactsSHA256 != c.Inputs.ArtifactsSHA256 {
		return false
	}
	for name, sum := range in.Files {
		if c.Inputs.Files[name] != sum {
			return false
		}
	}
	return true
}

// ---- Links ----

// applyLinks requires every target a conformance target links to have current
// passing evidence. It is derived on each run and never stored in receipts, so
// re-verifying the linked target heals the conformance result without a rerun.
func applyLinks(root string, file *manifest.File, plan []plannedCheck, receipts *os.Root) {
	for i := range plan {
		p := &plan[i]
		links := p.target.LinkedTargets()
		if p.target.Engine != engineConformance || len(links) == 0 {
			continue
		}
		c := &p.check
		c.LinkStatuses = make(map[string]string, len(links))
		var bad []string
		for _, id := range links {
			state := linkState(root, file, plan, receipts, id)
			c.LinkStatuses[id] = state
			if state != "fresh" {
				bad = append(bad, fmt.Sprintf("%s (%s)", id, state))
			}
		}
		if len(bad) > 0 && (c.passes() || c.Freshness == "stale" && c.ErrorCode != "inputs_changed") {
			c.fail("linked_target_unverified", "linked target(s) lack current passing evidence: "+strings.Join(bad, ", ")+"; run vergo verify "+strings.Join(links, " "), c.Freshness)
		}
	}
}

func linkState(root string, file *manifest.File, plan []plannedCheck, receipts *os.Root, id string) string {
	var checks []verificationCheck
	for _, p := range plan {
		if p.target.Name == id {
			checks = append(checks, p.check)
		}
	}
	if len(checks) == 0 {
		// Not selected: judge its stored receipt against the current inputs.
		linked, err := verificationPlan(file, []string{id})
		if err != nil {
			return "failed"
		}
		for i := range linked {
			linked[i].readStatus(root, receipts)
			checks = append(checks, linked[i].check)
		}
	}
	rank := map[string]int{"fresh": 0, "missing": 1, "stale": 2, "failed": 3}
	worst := "fresh"
	for _, c := range checks {
		state := "failed"
		switch {
		case c.passes():
			state = "fresh"
		case c.Freshness == "stale":
			state = "stale"
		case c.Freshness == "missing":
			state = "missing"
		}
		if rank[state] > rank[worst] {
			worst = state
		}
	}
	return worst
}

// matchesModel is shared by verification and per-test diagnostics. The
// caller checks the spec closure separately. Only a declared test (or
// one of its subtests) can supply a generated campaign for this target.
func (p *plannedCheck) matchesModel(root string, a conformance.Artifact, linked manifest.Target) bool {
	test, _, _ := strings.Cut(a.Test, "/")
	if a.Kind != "mbt" || a.GeneratedTraces <= 0 || !slices.Contains(p.target.Tests, test) {
		return false
	}
	rel, err := p.moduleRelativeSpec(root, a.Spec)
	return err == nil && rel == linked.Spec && a.Module == linked.Module && a.Invariant == linked.Invariant
}

// checkRelationships runs for both new and recorded evidence. Every model
// needs a generated campaign, although the same Go test package may also
// validate a separate monitor specification or replay saved executions.
func (p *plannedCheck) checkRelationships(root string, artifacts []conformance.Artifact) error {
	if len(p.relations) != len(p.target.Implements)+len(p.target.UsesKernel) {
		return errors.New("unresolved conformance relationship")
	}
	for _, linked := range p.relations {
		if linked.Engine == engineQuint {
			// conformanceOutcome already compared each digest to the entire
			// current spec closure. Require the exact module-relative path too.
			if !slices.ContainsFunc(artifacts, func(a conformance.Artifact) bool {
				return p.matchesModel(root, a, linked)
			}) {
				return fmt.Errorf("implements %s requires generated MBT for %s with module %q and invariant %q", linked.Name, linked.Spec, linked.Module, linked.Invariant)
			}
			continue
		}
		if err := p.checkKernelPackage(root, linked); err != nil {
			return err
		}
	}
	return nil
}

// Match the normal Go dependency graph, excluding imports found only in
// *_test.go files. A package dependency cannot establish a function call.
func (p *plannedCheck) checkKernelPackage(root string, kernel manifest.Target) error {
	ctx, cancel := context.WithTimeout(context.Background(), multiEngineTimeout)
	defer cancel()
	list := func(pattern string, deps bool) ([]string, error) {
		args := []string{"list"}
		if deps {
			args = append(args, "-deps")
		}
		if p.target.RaceEnabled() {
			args = append(args, "-race")
		}
		cmd := exec.CommandContext(ctx, "go", append(args, pattern)...)
		cmd.Env = p.platform().Environ()
		cmd.Dir = root
		b, err := cmd.Output()
		if err != nil {
			return nil, fmt.Errorf("uses_kernel %s: go list %s failed: %w", kernel.Name, pattern, err)
		}
		return strings.Fields(string(b)), nil
	}
	pkg, err := list(kernel.Package, false)
	if err != nil {
		return err
	}
	deps, err := list(p.target.Package, true)
	if err != nil {
		return err
	}
	if len(pkg) != 1 || !slices.Contains(deps, pkg[0]) {
		return fmt.Errorf("uses_kernel %s requires %s to include %s in its non-test dependency graph", kernel.Name, p.target.Package, kernel.Package)
	}
	return nil
}

// writeCampaign says what a passing campaign tried, and what it did not.
func writeCampaign(out *strings.Builder, a conformance.Artifact) {
	line := func(format string, args ...any) { fmt.Fprintf(out, "  "+format+"\n", args...) }
	switch {
	case a.GeneratedTraces > 0:
		line("%s tried %s from the model, %d of them different, with up to %s each.", a.Test, plural(a.GeneratedTraces, "sequence"), min(a.UniqueTraces, a.GeneratedTraces), plural(a.LongestTrace, "step"))
		if a.SavedTraces > 0 {
			line("It also tried %s.", plural(a.SavedTraces, "saved sequence"))
		}
	default:
		line("%s tried %s, and none from the model.", a.Test, plural(a.SavedTraces, "saved sequence"))
	}
	if len(a.Coverage) > 0 {
		var reached []string
		for _, gate := range a.Coverage {
			text := fmt.Sprintf("%s in %d", gate.Name, gate.ReachedTraces)
			if len(reached) == 0 {
				text = fmt.Sprintf("%s in %s", gate.Name, plural(gate.ReachedTraces, "sequence"))
			}
			if gate.MinTraces > 1 {
				text += fmt.Sprintf(" (needs %d)", gate.MinTraces)
			}
			if a.GeneratedTraces > 0 && gate.Scope != "generated" {
				text += " (" + gate.Scope + ")"
			}
			reached = append(reached, text)
		}
		line("Required steps and events that it reached: %s.", strings.Join(reached, ", "))
	}
	if len(a.Observe) > 0 {
		line("It compared only %s.", strings.Join(a.Observe, ", "))
	}
	if a.Status != "conformance_passed" {
		return
	}
	if len(a.UntestedActions) > 0 {
		line("⚠ never tested, because no sequence reached them: %s", strings.Join(a.UntestedActions, ", "))
	}
	if a.GeneratedTraces == 0 {
		return
	}
	if a.UniqueTraces*2 < a.GeneratedTraces {
		line("⚠ Most sequences were repeats, so this tried little. The model may allow too few steps.")
	}
	if a.LongestTrace < a.MaxSteps {
		line("⚠ No sequence got past step %d of %d. The model allows no step after that.", a.LongestTrace, a.MaxSteps)
	}
	if a.SeedFixed {
		line("Every run tries the same sequences, because the test sets Seed to %s. Remove it to try new ones each time.", a.Seed)
	}
	line("Steps that the model does not allow were not tried. See vergo help connect.")
}

func writeConformanceScope(out *strings.Builder, c verificationCheck) {
	var r conformanceReport
	if json.Unmarshal(c.Report, &r) != nil {
		return
	}
	for _, a := range r.Artifacts {
		if a.Method == "mbt" {
			writeCampaign(out, a)
			continue
		}
		fmt.Fprintf(out, "  %s %s", a.Test, a.Method)
		if a.Status != "conformance_passed" {
			fmt.Fprintf(out, " %s", a.Status)
		}
		switch a.Method {
		case "linearizability":
			fmt.Fprintf(out, " operations=%d segments=%d max_overlap=%d", a.Ops, a.Segments, a.MaxOverlap)
		case "causal_exhaustive":
			fmt.Fprintf(out, " events=%d nodes=%d orders=%d limit=%d exhausted=%t", a.Ops, a.Nodes, a.Orders, a.MaxOrders, a.Exhausted)
			if l := a.CausalLimits; l != nil {
				fmt.Fprintf(out, " max_events=%d max_dependencies=%d max_event_bytes=%d max_source_bytes=%d batch=%d timeout_seconds=%d", l.MaxEvents, l.MaxDependencies, l.MaxEventBytes, l.MaxSourceBytes, l.BatchSize, l.TimeoutSeconds)
			}
		case "causal_monitor":
			fmt.Fprintf(out, " events=%d nodes=%d (one causal order)", a.Ops, a.Nodes)
		}
		for i, event := range a.Witness {
			if i == 0 {
				out.WriteString("\n    unsafe prefix ")
			} else {
				out.WriteString(" -> ")
			}
			fmt.Fprintf(out, "%q#%d", event.Node, event.Seq)
		}
		out.WriteByte('\n')
	}
	if !c.passes() {
		return
	}
	if len(c.Implements) > 0 {
		fmt.Fprintf(out, "  The model is checked by %s.\n", strings.Join(c.Implements, ", "))
	}
	if len(c.UsesKernel) > 0 {
		fmt.Fprintf(out, "  uses_kernel %v (package dependency only, calls remain trusted)\n", c.UsesKernel)
	}
}
