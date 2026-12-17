package main

import (
	"cmp"
	"context"
	"encoding/json"
	"errors"
	"fmt"
	"io/fs"
	"os"
	"os/exec"
	"path"
	"path/filepath"
	"reflect"
	"runtime"
	"runtime/debug"
	"slices"
	"strings"
	"time"

	"github.com/nickethier/vergo/internal/conformance"
	"github.com/nickethier/vergo/internal/evidence"
	"github.com/nickethier/vergo/internal/manifest"
	"github.com/nickethier/vergo/internal/quint"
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

func (p *plannedCheck) recheck(root string) {
	if p.target.IsPlatformSpecific() {
		p.recheckLean(root)
		return
	}
	c := &p.check
	if c.Inputs == nil {
		return
	}
	after, pkg, _, err := p.collectMulti(root, c.Inputs, c.Report)
	if err != nil {
		c.fail("freshness_unknown", "could not recheck inputs: "+relativeDiagnostic(root, err.Error()), "unknown")
		return
	}
	if pkg != c.Package || !reflect.DeepEqual(c.Inputs, after) || c.Status == "inputs_changed" {
		c.fail("inputs_changed", "verification inputs changed during the run", "stale")
		return
	}
	c.Freshness = "fresh"
	p.markEvidence()
}

// markEvidence records the claim of a fresh, passing non-Lean check.
func (p *plannedCheck) markEvidence() {
	if c := &p.check; passingStatus(p.target.Engine, c.Status) {
		c.Translation, c.Property = "not_applicable", c.Status
	}
}

// statusMulti reads freshness for a stored non-Lean receipt.
func (p *plannedCheck) statusMulti(root string, prior verificationCheck) {
	c := &p.check
	current, pkg, _, err := p.collectMulti(root, prior.Inputs, prior.Report)
	if pkg != "" {
		c.Package = pkg
	}
	if err != nil {
		c.fail("freshness_unknown", "could not recheck inputs: "+relativeDiagnostic(root, err.Error()), "unknown")
		return
	}
	if !reflect.DeepEqual(current, prior.Inputs) || pkg != prior.Package {
		c.fail("stale_receipt", "recorded inputs differ from current inputs", "stale")
		return
	}
	c.Freshness, c.Eligibility = "fresh", prior.Eligibility
	if passingStatus(p.target.Engine, prior.Status) {
		if prior.Freshness != "fresh" || prior.Eligibility != "eligible" || prior.ErrorCode != "" || prior.Error != "" || !p.validReport(root) {
			c.fail("invalid_receipt", "receipt lacks a complete report for these inputs", "unknown")
			return
		}
		p.markEvidence()
	}
}

func (p *plannedCheck) collectMulti(root string, prior *verificationInputs, priorReport json.RawMessage) (*verificationInputs, string, string, error) {
	if p.target.Engine == engineQuint {
		in, _, code, err := p.collectQuint(root)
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
	in := &verificationInputs{TargetSHA256: digest(data), Files: make(map[string]string), Verifier: "(devel)"}
	if info, ok := debug.ReadBuildInfo(); ok && info.Main.Version != "" {
		in.Verifier = info.Main.Version
	}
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
			return "", nil, fmt.Errorf("Quint module %s is outside the Go module", key)
		}
		real, err := filepath.EvalSymlinks(filepath.Join(root, filepath.FromSlash(key)))
		if err != nil {
			return "", nil, err
		}
		if rel, err := filepath.Rel(realRoot, real); err != nil || !filepath.IsLocal(rel) {
			return "", nil, fmt.Errorf("Quint module %s resolves outside the Go module", key)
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
	Domain        string             `json:"domain"`
	Status        string             `json:"status"`
	Mode          string             `json:"mode"`
	Module        string             `json:"module,omitempty"`
	Invariant     string             `json:"invariant"`
	Seed          string             `json:"seed,omitempty"`
	QuintVersion  string             `json:"quint_version"`
	SpecSHA256    string             `json:"spec_sha256"`
	Simulation    *quintSimulation   `json:"simulation,omitempty"`
	Observations  []quintObservation `json:"observations,omitempty"`
	BMC           *quintBMC          `json:"bmc,omitempty"`
	TrustBoundary string             `json:"trust_boundary"`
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
	MaxSteps   int    `json:"max_steps"`
	DurationMS int64  `json:"duration_ms"`
}

func (p *plannedCheck) collectQuint(root string) (*verificationInputs, *quint.Runner, string, error) {
	runner, version, code, err := resolveQuint()
	if err != nil {
		return nil, nil, code, err
	}
	in, code, err := p.baseInputs()
	if err != nil {
		return nil, nil, code, err
	}
	in.QuintVersion = version
	in.SpecSHA256, in.Files, err = specClosureFiles(root, p.target.Spec)
	if err != nil {
		return nil, nil, "input_error", fmt.Errorf("read %s: %w", p.target.Spec, err)
	}
	return in, runner, "", nil
}

func (p *plannedCheck) quintMode() string {
	if p.target.Mode == "" {
		return "sim"
	}
	return p.target.Mode
}

func (p *plannedCheck) bmcSteps() int {
	if p.quintMode() == "both" && p.target.BMCMaxSteps != 0 {
		return p.target.BMCMaxSteps
	}
	return cmp.Or(p.target.MaxSteps, defaultBMCSteps)
}

func (p *plannedCheck) runQuint(root string) {
	c := &p.check
	in, runner, code, err := p.collectQuint(root)
	if err != nil {
		c.fail(code, relativeDiagnostic(root, err.Error()), "unknown")
		return
	}
	c.Inputs = in
	ctx, cancel := context.WithTimeout(context.Background(), multiEngineTimeout)
	defer cancel()
	t := p.target
	spec := filepath.Join(root, filepath.FromSlash(t.Spec))
	mode := p.quintMode()
	rep := quintReport{
		Domain: "quint_specification", Mode: mode, Module: t.Module, Invariant: t.Invariant,
		QuintVersion: in.QuintVersion, SpecSHA256: in.SpecSHA256,
	}
	status, message := p.execQuint(ctx, runner, spec, mode, &rep)
	rep.Status = status
	rep.TrustBoundary = quintTrustBoundary(mode, &rep)
	if raw, err := json.Marshal(rep); err == nil {
		c.Report = raw
	}
	if !passingStatus(engineQuint, status) {
		// A refuted invariant or vacuous spec is a completed, authoritative result.
		c.Completed = status == "refuted" || status == "vacuous_spec"
		c.fail(status, relativeDiagnostic(root, clip(message, 4000)), "unknown")
		return
	}
	c.Completed, c.Eligibility, c.Status = true, "eligible", status
}

// execQuint runs the configured Quint checks and returns the outcome status:
// simulated, checked_bounded, refuted, vacuous_spec, quint_error or timeout.
func (p *plannedCheck) execQuint(ctx context.Context, r *quint.Runner, spec, mode string, rep *quintReport) (string, string) {
	t := p.target
	fail := func(err error) (string, string) {
		if errors.Is(err, context.DeadlineExceeded) {
			return "timeout", err.Error()
		}
		return "quint_error", err.Error()
	}
	if err := r.Typecheck(ctx, spec); err != nil {
		return fail(err)
	}
	if mode == "sim" || mode == "both" {
		samples, steps := cmp.Or(t.Samples, defaultSamples), cmp.Or(t.MaxSteps, defaultSimSteps)
		sim, err := r.Simulate(ctx, quint.SimOpts{Spec: spec, Main: t.Module, Invariant: t.Invariant, Samples: samples, MaxSteps: steps, Seed: t.Seed})
		if err != nil {
			return fail(err)
		}
		rep.Simulation = &quintSimulation{sim.Status, samples, steps, sim.Seed, sim.Duration.Milliseconds()}
		rep.Seed = sim.Seed
		if sim.Status != "simulated" {
			return "refuted", fmt.Sprintf("invariant %s violated in simulation (seed %s)", t.Invariant, sim.Seed)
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
	if mode == "bmc" || mode == "both" {
		steps := p.bmcSteps()
		bmc, err := r.VerifyBMC(ctx, quint.BMCOpts{Spec: spec, Main: t.Module, Invariant: t.Invariant, MaxSteps: steps})
		if err != nil {
			return fail(err)
		}
		rep.BMC = &quintBMC{bmc.Status, steps, bmc.Duration.Milliseconds()}
		if bmc.Status != "checked_bounded" {
			return "refuted", fmt.Sprintf("invariant %s violated within %d steps", t.Invariant, steps)
		}
		return "checked_bounded", ""
	}
	return "simulated", ""
}

func quintTrustBoundary(mode string, rep *quintReport) string {
	const spec = "Checks the Quint specification only; it does not verify the Go implementation. "
	switch {
	case rep.BMC != nil && rep.Simulation != nil:
		return spec + fmt.Sprintf("Random simulation plus Apalache bounded model checking to %d steps; not an unbounded proof.", rep.BMC.MaxSteps)
	case rep.BMC != nil:
		return spec + fmt.Sprintf("Apalache bounded model checking to %d steps; not an unbounded proof.", rep.BMC.MaxSteps)
	}
	return spec + "Random simulation samples executions; it is not exhaustive and not a proof."
}

// validQuintReport re-derives the pass decision from the stored report so an
// edited receipt cannot claim more than the recorded checks established.
func (p *plannedCheck) validQuintReport() bool {
	c, t := p.check, p.target
	var rep quintReport
	if c.Inputs == nil || !c.Completed || json.Unmarshal(c.Report, &rep) != nil ||
		rep.Status != c.Status || rep.Mode != p.quintMode() || rep.Module != t.Module || rep.Invariant != t.Invariant ||
		rep.QuintVersion != c.Inputs.QuintVersion || rep.SpecSHA256 == "" || rep.SpecSHA256 != c.Inputs.SpecSHA256 ||
		rep.Domain != "quint_specification" || rep.TrustBoundary != quintTrustBoundary(rep.Mode, &rep) {
		return false
	}
	wantSim, wantBMC := rep.Mode == "sim" || rep.Mode == "both", rep.Mode == "bmc" || rep.Mode == "both"
	if wantSim != (rep.Simulation != nil) || wantBMC != (rep.BMC != nil) {
		return false
	}
	if sim := rep.Simulation; sim != nil {
		if sim.Status != "simulated" || sim.Samples != cmp.Or(t.Samples, defaultSamples) ||
			sim.MaxSteps != cmp.Or(t.MaxSteps, defaultSimSteps) || sim.Seed == "" ||
			sim.Seed != rep.Seed || (t.Seed != "" && sim.Seed != t.Seed) {
			return false
		}
	}
	if bmc := rep.BMC; bmc != nil && (bmc.Status != "checked_bounded" ||
		bmc.MaxSteps != p.bmcSteps()) {
		return false
	}
	if len(rep.Observations) != len(t.Observations) {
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

const conformanceTrustBoundary = "Go tests check only the exercised traces and observed event streams. Passing results do not cover all possible behaviors."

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

func (p *plannedCheck) packageDir(root string) string {
	return filepath.Join(root, filepath.FromSlash(strings.TrimPrefix(p.target.Package, "./")))
}

func (p *plannedCheck) collectConformance(root string, prior *verificationInputs, priorReport json.RawMessage) (*verificationInputs, string, string, error) {
	t := p.target
	if _, err := exec.LookPath("go"); err != nil {
		return nil, "", "tool_missing", errors.New("Go executable is unavailable; install the module's Go toolchain and rerun vergo doctor")
	}
	build, err := evidence.CollectTest(root, t.Package, t.RaceEnabled())
	if err != nil {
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
	tests, err := conformanceTestFiles(root, t.Package)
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
	if t.QuintRequired() || (prior != nil && prior.QuintVersion != "") {
		_, in.QuintVersion, code, err = resolveQuint()
		if err != nil {
			return nil, pkg, code, err
		}
	}
	return in, pkg, "", nil
}

// conformanceTestFiles lists the package's test sources and testdata as
// module-relative slash paths.
func conformanceTestFiles(root, pattern string) ([]string, error) {
	cmd := exec.Command("go", "list", "-json=Dir,TestGoFiles,XTestGoFiles,TestEmbedFiles,XTestEmbedFiles", pattern)
	cmd.Dir = root
	out, err := cmd.Output()
	if err != nil {
		return nil, fmt.Errorf("go list test files failed (%v)", err)
	}
	var listed struct {
		Dir                                                        string
		TestGoFiles, XTestGoFiles, TestEmbedFiles, XTestEmbedFiles []string
	}
	if err := json.Unmarshal(out, &listed); err != nil {
		return nil, err
	}
	realRoot, err := filepath.EvalSymlinks(root)
	if err != nil {
		return nil, err
	}
	dir, err := filepath.EvalSymlinks(listed.Dir)
	if err != nil {
		return nil, err
	}
	rel, err := filepath.Rel(realRoot, dir)
	if err != nil || !filepath.IsLocal(rel) && rel != "." {
		return nil, errors.New("conformance package is outside the module")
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
			return nil, errors.New("testdata must be a regular directory, not a symlink")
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
			return nil, err
		}
	} else if !errors.Is(err, os.ErrNotExist) {
		return nil, err
	}
	slices.Sort(names)
	return slices.Compact(names), nil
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
	cmd.Env = slices.DeleteFunc(os.Environ(), func(kv string) bool {
		return strings.HasPrefix(kv, conformance.EnvArtifactDir+"=") || strings.HasPrefix(kv, "VERGO_REQUIRE_QUINT=")
	})
	cmd.Env = append(cmd.Env, conformance.EnvArtifactDir+"="+artifactDir)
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
		c.Completed = readErr == nil && status != "timeout" && status != "input_error" && status != "inputs_changed"
		c.fail(status, relativeDiagnostic(root, clip(message, 4000)), "unknown")
		return
	}
	c.Completed, c.Eligibility, c.Status = true, "eligible", status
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
		for tf, replayedSHA := range a.TraceFiles {
			rel, err := p.moduleRelativeSpec(root, tf)
			if err != nil {
				inputErr = errors.Join(inputErr, fmt.Errorf("conformance trace %q: %w", tf, err))
				continue
			}
			sum, err := hashRootFile(moduleRoot, filepath.FromSlash(rel))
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
			}
			in.Files[rel] = sum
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
		return "conformance_failed", fmt.Sprintf("go test failed: %v\n%s", runErr, clip(strings.TrimSpace(string(output)), 2000))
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
	rel, err := filepath.Rel(root, filepath.Join(p.packageDir(root), spec))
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

func consistentArtifact(a conformance.Artifact) bool {
	if a.Version != 1 || a.Error != "" || (a.Spec == "") != (a.SpecSHA256 == "") {
		return false
	}
	switch a.Kind {
	case "trace":
		// Exact validation can explicitly allow an empty history.
		return a.Spec != "" && a.QuintVersion != "" && a.Ops >= 0 && a.Segments >= 0 &&
			a.Segments <= a.Ops && (a.Ops == 0) == (a.Segments == 0)
	case "mbt":
		if a.TracesRun <= 0 || a.TracesRun != a.PassedTraces || a.FailedTraces != 0 {
			return false
		}
		if a.QuintVersion != "" && (a.Spec == "" || a.Seed == "") {
			return false
		}
		if a.QuintVersion == "" && len(a.TraceFiles) == 0 {
			return false
		}
		for dir, names := range a.TraceDirs {
			for _, name := range names {
				if a.TraceFiles[filepath.Join(dir, name)] == "" {
					return false
				}
			}
		}
		for _, gate := range a.Coverage {
			if !gate.Passed || gate.MinTraces < 0 || gate.ReachedTraces < gate.MinTraces || gate.ReachedTraces > a.TracesRun {
				return false
			}
		}
		return true
	}
	return false
}

func (p *plannedCheck) validConformanceReport(root string) bool {
	c, t := p.check, p.target
	var rep conformanceReport
	if c.Inputs == nil || !c.Completed || json.Unmarshal(c.Report, &rep) != nil || rep.Status != c.Status ||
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
		if p.target.Engine != engineConformance || len(p.target.Links) == 0 {
			continue
		}
		c := &p.check
		c.LinkStatuses = make(map[string]string, len(p.target.Links))
		var bad []string
		for _, id := range p.target.Links {
			state := linkState(root, file, plan, receipts, id)
			c.LinkStatuses[id] = state
			if state != "fresh" {
				bad = append(bad, fmt.Sprintf("%s (%s)", id, state))
			}
		}
		if len(bad) > 0 && (c.passes() || c.Freshness == "stale") {
			c.fail("linked_target_unverified", "linked target(s) lack current passing evidence: "+strings.Join(bad, ", ")+"; run vergo verify "+strings.Join(p.target.Links, " "), c.Freshness)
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
