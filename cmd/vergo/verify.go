package main

import (
	"bytes"
	"context"
	"crypto/rand"
	"crypto/sha256"
	"encoding/hex"
	"encoding/json"
	"errors"
	"fmt"
	"io"
	"maps"
	"os"
	"os/exec"
	"path/filepath"
	"reflect"
	"slices"
	"strings"
	"time"

	"github.com/nickethier/vergo/internal/check"
	"github.com/nickethier/vergo/internal/contracts"
	"github.com/nickethier/vergo/internal/evidence"
	"github.com/nickethier/vergo/internal/lean"
	"github.com/nickethier/vergo/internal/manifest"
)

const receiptDirectory = ".vergo"

type verificationReport struct {
	ManifestSHA256 string `json:"manifest_sha256"`
	verificationCounts
	Checks []verificationCheck `json:"checks"`
}

type verificationCounts struct {
	Required  int `json:"required"`
	Completed int `json:"completed"`
	Passed    int `json:"passed"`
	Failed    int `json:"failed"`
}

type verificationCheck struct {
	Target       string              `json:"target"`
	Platform     string              `json:"platform"`
	Engine       string              `json:"engine"`
	Selector     string              `json:"package_selector"`
	Package      string              `json:"package,omitempty"`
	Function     string              `json:"function,omitempty"`
	Machine      []string            `json:"machine,omitempty"`
	Profile      string              `json:"profile"`
	Spec         string              `json:"spec,omitempty"`
	Contract     string              `json:"contract,omitempty"`
	Proof        string              `json:"proof"`
	HelperProofs []string            `json:"helper_proofs,omitempty"`
	Status       string              `json:"status"`
	ClaimTier    string              `json:"claim_tier,omitempty"`
	Tests        []string            `json:"tests,omitempty"`
	Links        []string            `json:"links,omitempty"`
	Implements   []string            `json:"implements,omitempty"`
	UsesKernel   []string            `json:"uses_kernel,omitempty"`
	LinkStatuses map[string]string   `json:"link_statuses,omitempty"`
	Eligibility  string              `json:"eligibility"`
	Translation  string              `json:"translation"`
	Property     string              `json:"property"`
	Freshness    string              `json:"freshness"`
	Completed    bool                `json:"completed"`
	ErrorCode    string              `json:"error_code,omitempty"`
	Error        string              `json:"error,omitempty"`
	Rerun        string              `json:"rerun"`
	Receipt      string              `json:"receipt"`
	Recorded     bool                `json:"recorded,omitempty"`
	CheckedAt    *time.Time          `json:"checked_at,omitempty"`
	AgeSeconds   *int64              `json:"age_seconds,omitempty"`
	Warnings     []checkWarning      `json:"warnings,omitempty"`
	Diagnostics  []proofDiagnostic   `json:"diagnostics,omitempty"`
	Assumptions  []string            `json:"assumptions,omitempty"`
	Inputs       *verificationInputs `json:"inputs,omitempty"`
	Report       json.RawMessage     `json:"report,omitempty"`
}

type verificationInputs struct {
	TargetSHA256    string            `json:"target_sha256"`
	BuildSHA256     string            `json:"build_sha256,omitempty"`
	GoVersion       string            `json:"go_version,omitempty"`
	LeanVersion     string            `json:"lean_version,omitempty"`
	LeanSHA256      string            `json:"lean_sha256,omitempty"`
	QuintVersion    string            `json:"quint_version,omitempty"`
	SpecSHA256      string            `json:"spec_sha256,omitempty"`
	ArtifactsSHA256 string            `json:"artifacts_sha256,omitempty"`
	Verifier        string            `json:"verifier_version"`
	VerifierSHA256  string            `json:"verifier_sha256"`
	Files           map[string]string `json:"files"`
}

type verificationReceipt struct {
	Version   int               `json:"version"`
	CheckedAt time.Time         `json:"checked_at"`
	Check     verificationCheck `json:"check"`
}

type plannedCheck struct {
	testDir   string // actual package directory from go list, also for full import paths
	target    manifest.Target
	check     verificationCheck
	relations []manifest.Target
}

func verifyModule(root string, args []string, statusOnly bool, live io.Writer) (any, string, error) {
	isFull := func(s string) bool { return s == "--full" }
	full := slices.ContainsFunc(args, isFull)
	args = slices.DeleteFunc(slices.Clone(args), isFull)
	if namesPackages(args) {
		if statusOnly {
			return nil, "", moduleError("invalid_arguments", errors.New("rule results are not stored; run vergo verify with the same arguments"))
		}
		return verifyRules(root, args, live)
	}
	mode := runChecks
	if statusOnly {
		mode = readEvidence
	}
	result, text, err := inspectModule(root, args, mode)
	if r, ok := result.(verificationReport); ok && !full {
		return r.brief(), verificationText(r, statusOnly), err
	}
	return result, text, err
}

type checkMode int

const (
	readEvidence checkMode = iota
	explainRecorded
	runChecks
)

func inspectModule(root string, args []string, mode checkMode) (any, string, error) {
	statusOnly := mode != runChecks
	manifestPath := filepath.Join(root, manifest.Filename)
	manifestSHA, err := hashRegularFile(manifestPath)
	if errors.Is(err, os.ErrNotExist) {
		return nil, "", moduleError("manifest_missing", fmt.Errorf("%s is missing; run vergo init, or vergo verify ./... to prove Go rules", manifest.Filename))
	}
	if err != nil {
		return nil, "", moduleError("invalid_manifest", errors.New(relativeDiagnostic(root, err.Error())))
	}
	file, err := manifest.Load(root)
	if err != nil {
		return nil, "", moduleError("invalid_manifest", errors.New(relativeDiagnostic(root, err.Error())))
	}
	if after, err := hashRegularFile(manifestPath); err != nil || after != manifestSHA {
		return nil, "", moduleError("inputs_changed", errors.New("manifest changed while loading"))
	}
	plan, err := verificationPlan(file, args)
	if err != nil {
		return nil, "", err
	}
	if mode == explainRecorded && (len(plan) != 1 || isLeanEngine(plan[0].target.Engine)) {
		return nil, "", moduleError("inputs_changed", errors.New("expected one Quint or Go conformance target"))
	}
	result := verificationReport{
		ManifestSHA256:     manifestSHA,
		verificationCounts: verificationCounts{Required: len(plan)},
		Checks:             make([]verificationCheck, 0, len(plan)),
	}
	receipts, err := openReceipts(root, !statusOnly)
	if err != nil && !(statusOnly && errors.Is(err, os.ErrNotExist)) {
		return nil, "", moduleError("receipt_error", err)
	}
	if receipts != nil {
		defer receipts.Close()
	}
	if statusOnly {
		for i := range plan {
			plan[i].readStatus(root, receipts)
		}
	} else {
		for i := range plan {
			plan[i].run(root)
		}
		// Recheck successful work after the whole matrix. An edit during a
		// later proof can invalidate evidence from an earlier platform.
		for i := range plan {
			plan[i].recheck(root)
		}
	}
	manifestAfter, manifestErr := hashRegularFile(manifestPath)
	for i := range plan {
		c := &plan[i].check
		if manifestErr != nil || manifestAfter != manifestSHA {
			c.fail("inputs_changed", "manifest changed during verification or status", "stale")
		}
		c.settleClaimTier()
		if !statusOnly {
			if err := writeReceipt(receipts, *c); err != nil {
				c.fail("receipt_error", "cannot store receipt: "+err.Error(), "unknown")
			}
		}
	}
	// Explain needs the validated local verdict before a missing or stale
	// dependency can demote the whole target. Never infer it from a
	// linked_target_unverified status in a stored failed receipt.
	localPassed := mode == explainRecorded && plan[0].check.passes()
	applyLinks(root, file, plan, receipts)
	for i := range plan {
		c := &plan[i].check
		if c.Completed {
			result.Completed++
		}
		if c.passes() {
			result.Passed++
		}
		c.annotate()
		result.Checks = append(result.Checks, *c)
	}
	result.Failed = result.Required - result.Passed
	if mode == explainRecorded {
		return explainEvidence(root, plan, result, localPassed)
	}
	var resultErr error
	if !result.allPassed() {
		code := "verification_failed"
		if statusOnly {
			code = "evidence_incomplete"
		}
		resultErr = moduleError(code, fmt.Errorf("%d of %d required checks have current proof evidence", result.Passed, result.Required))
	}
	return result, verificationSummary(result, statusOnly), resultErr
}

// allPassed is the common success condition for verify and status.
// Keep the nonempty requirement here as well as in verificationPlan.
func (c verificationCounts) allPassed() bool {
	return c.Required > 0 && c.Completed == c.Required && c.Passed == c.Required && c.Failed == 0
}

func verificationPlan(file *manifest.File, names []string) ([]plannedCheck, error) {
	selected := make(map[string]bool, len(names))
	for _, name := range names {
		if selected[name] {
			return nil, moduleError("duplicate_selection", fmt.Errorf("target %q selected more than once", name))
		}
		if !slices.ContainsFunc(file.Targets, func(t manifest.Target) bool { return t.Name == name }) {
			return nil, moduleError("unknown_target", fmt.Errorf("target %q is absent from %s; run vergo status to review targets", name, manifest.Filename))
		}
		selected[name] = true
	}
	var plan []plannedCheck
	for _, t := range file.Targets {
		if len(selected) > 0 && !selected[t.Name] {
			continue
		}
		var relations []manifest.Target
		if len(t.Implements)+len(t.UsesKernel) > 0 {
			for _, other := range file.Targets {
				if slices.Contains(t.Implements, other.Name) || slices.Contains(t.UsesKernel, other.Name) {
					relations = append(relations, other)
				}
			}
		}
		for _, platform := range checkPlatforms(file, t) {
			c := verificationCheck{
				Target: t.Name, Platform: platform, Engine: t.Engine, Selector: t.Package,
				Function: t.Func, Machine: t.Machine, Profile: t.Profile, Spec: t.Spec,
				Contract: t.Contract, Proof: t.Proof, HelperProofs: t.HelperProofs,
				Status: "unknown", Eligibility: "unknown", Translation: "unknown", Property: "unknown", Freshness: "unknown",
				Tests: t.Tests, Links: t.Links, Implements: t.Implements, UsesKernel: t.UsesKernel,
				Rerun: "vergo verify " + t.Name, Receipt: receiptDirectory + "/" + digest([]byte(t.Name+"\x00"+platform)) + ".json",
			}
			plan = append(plan, plannedCheck{target: t, check: c, relations: relations})
		}
	}
	if len(plan) == 0 {
		return nil, moduleError("empty_selection", errors.New("no target-platform checks selected; add a target with vergo add"))
	}
	return plan, nil
}

func (c *verificationCheck) fail(code, message, freshness string) {
	c.Status, c.ErrorCode, c.Error, c.Freshness = code, code, message, freshness
	c.Translation, c.Property, c.ClaimTier = "unknown", "unknown", ""
}

func (p *plannedCheck) runLean(root string) {
	c := &p.check
	err := withVerificationPlatform(c.Platform, func() {
		var code string
		var err error
		c.Inputs, c.Package, code, err = p.collect(root)
		if err != nil {
			c.fail(code, relativeDiagnostic(root, err.Error()), "unknown")
			return
		}
		var output bytes.Buffer
		err = run(p.checkArgs(), &output)
		var engine engineResult
		if json.Unmarshal(output.Bytes(), &engine) == nil && engine.Action == "check" && engine.Status != "" {
			c.Report = append(json.RawMessage(nil), output.Bytes()...)
			c.Completed = true
			if engine.Status == "unsupported" {
				c.Eligibility = "unsupported"
			} else if engine.IR != "" {
				c.Eligibility = "eligible"
			}
		}
		if err != nil {
			code := "check_error"
			switch {
			case errors.Is(err, context.DeadlineExceeded):
				code = "timeout"
			case engine.Status == "unsupported":
				code = "unsupported"
			case strings.Contains(err.Error(), "changed during verification"):
				code = "inputs_changed"
			case strings.HasPrefix(err.Error(), "Lean module Model "):
				code = "translation_error"
			case strings.HasPrefix(err.Error(), "Lean module Contract "):
				code = "contract_error"
			case engine.Lean != "" || strings.HasPrefix(err.Error(), "Lean module "):
				code = "proof_error"
			}
			c.fail(code, relativeDiagnostic(root, err.Error()), "unknown")
			return
		}
		if !c.hasProof() {
			c.fail("missing_results", "checker returned an incomplete or mismatched proof report", "unknown")
			return
		}
		c.Status = "model_proved"
	})
	if err != nil {
		c.fail("platform_error", err.Error(), "unknown")
	}
}

func (p plannedCheck) checkArgs() []string {
	t := p.target
	args := []string{"check", "-pkg", t.Package, "-profile", t.Profile, "-proof", t.Proof}
	if t.Func != "" {
		args = append(args, "-func", t.Func)
	} else {
		args = append(args, "-machine", strings.Join(t.Machine, ","))
	}
	if t.Contract != "" {
		args = append(args, "-contract", t.Contract)
	}
	if t.Spec != "" {
		args = append(args, "-spec", t.Spec)
	}
	for _, helper := range t.HelperProofs {
		args = append(args, "-helper-proof", helper)
	}
	return args
}

type engineResult struct {
	ClaimScope                                                          string `json:"claim_scope"`
	Action, Package, Profile, Function, Spec, Status, Lean, Translation string
	Methods                                                             []string
	Build                                                               evidence.Manifest
	IR                                                                  string              `json:"ir_sha256"`
	Contract                                                            string              `json:"contract_sha256"`
	Proof                                                               string              `json:"proof_sha256"`
	Modules                                                             map[string]string   `json:"module_sha256"`
	Interfaces                                                          *renderedInterfaces `json:"render_interfaces"`
	InterfacesSHA256                                                    string              `json:"render_interfaces_sha256"`
	ModelAssumptions                                                    map[string]string   `json:"model_assumptions"`
	Diagnostics                                                         []check.Diagnostic  `json:"lean_diagnostics"`
	RuleCheck                                                           check.RuleVerdict   `json:"rule_check"`
}

func (c verificationCheck) hasProof() bool {
	var e engineResult
	if c.Inputs == nil || !c.Completed || json.Unmarshal(c.Report, &e) != nil || e.Status != "model_proved" || e.Action != "check" ||
		e.Package != c.Package || e.Profile != c.Profile || e.Function != c.Function || !slices.Equal(e.Methods, c.Machine) ||
		(c.Spec != "" && e.Spec != c.Spec) || !e.Build.Matches(c.Inputs.BuildSHA256) || e.Lean != c.Inputs.LeanVersion ||
		e.Translation == "" || e.IR == "" || e.Contract == "" || e.Proof != c.Inputs.Files[c.Proof] ||
		(c.Contract != "" && e.Contract != c.Inputs.Files[c.Contract]) {
		return false
	}
	for _, name := range []string{"Model", "Contract", "Proof", "Audit"} {
		if _, ok := e.Modules[name]; !ok {
			return false
		}
	}
	for _, hash := range e.Modules {
		if len(hash) != 2*sha256.Size {
			return false
		}
		if _, err := hex.DecodeString(hash); err != nil {
			return false
		}
	}
	if !e.validRendering(len(c.Machine)) {
		return false
	}
	if len(c.HelperProofs) == 0 {
		return true
	}
	return c.helperProofsMatch()
}

func (e engineResult) validRendering(methods int) bool {
	if e.ClaimScope != modelScope || e.Interfaces == nil || len(e.Interfaces.Functions) != max(1, methods) || (e.Interfaces.Dispatch != nil) != (methods > 0) {
		return false
	}
	sum, err := renderingDigest(*e.Interfaces, e.ModelAssumptions, e.IR, e.Modules["Model"])
	return err == nil && sum == e.InterfacesSHA256
}

func (c verificationCheck) helperProofsMatch() bool {
	var raw map[string]json.RawMessage
	if json.Unmarshal(c.Report, &raw) != nil {
		return false
	}
	named := make(map[string]string)
	for _, helper := range c.HelperProofs {
		spec, path, ok := strings.Cut(helper, "=")
		if !ok {
			continue
		}
		contract, err := contracts.Source(spec)
		if err != nil {
			return false
		}
		named[digest([]byte(contract))] = c.Inputs.Files[path]
	}
	used := make(map[string]bool)
	i := 0
	for ; raw[helperKey(i)+"proof_sha256"] != nil; i++ {
		var proof string
		if json.Unmarshal(raw[helperKey(i)+"proof_sha256"], &proof) != nil {
			return false
		}
		if len(named) == 0 {
			if i >= len(c.HelperProofs) || proof != c.Inputs.Files[c.HelperProofs[i]] {
				return false
			}
			continue
		}
		var contract string
		if json.Unmarshal(raw[helperKey(i)+"contract_sha256"], &contract) != nil || proof != named[contract] {
			return false
		}
		used[contract] = true
	}
	if len(named) > 0 {
		return len(used) == len(named) && len(named) == len(c.HelperProofs)
	}
	return i == len(c.HelperProofs)
}

func (p *plannedCheck) collect(root string) (*verificationInputs, string, string, error) {
	if _, err := exec.LookPath("go"); err != nil {
		return nil, "", "tool_missing", errors.New("Go executable is unavailable; install the module's Go toolchain and rerun vergo doctor")
	}
	build, err := evidence.Collect(root, p.target.Package)
	if err != nil {
		return nil, "", "build_error", err
	}
	if len(build.Targets) != 1 || build.GOOS+"/"+build.GOARCH != p.check.Platform {
		return nil, "", "build_error", errors.New("expected one Go package in the selected build context")
	}
	pkg := build.Targets[0]
	for path := range build.Files {
		if strings.Contains(path, "/"+receiptDirectory+"/") {
			return nil, pkg, "build_error", fmt.Errorf("Go package inputs include the %s receipt directory", receiptDirectory)
		}
	}
	data, err := json.Marshal(p.target)
	if err != nil {
		return nil, pkg, "target_error", err
	}
	in := &verificationInputs{
		TargetSHA256: digest(data), BuildSHA256: build.Digest, GoVersion: build.GoVersion,
		Files: make(map[string]string), Verifier: verifierVersion(),
	}
	files := []string{p.target.Contract, p.target.Proof}
	for _, helper := range p.target.HelperProofs {
		_, path, ok := strings.Cut(helper, "=")
		if !ok {
			path = helper
		}
		files = append(files, path)
	}
	moduleRoot, err := os.OpenRoot(root)
	if err != nil {
		return nil, pkg, "input_error", err
	}
	defer moduleRoot.Close()
	for _, path := range files {
		if path == "" {
			continue
		}
		sum, err := hashRootFile(moduleRoot, filepath.FromSlash(path))
		if err != nil {
			return nil, pkg, "input_error", fmt.Errorf("read %s: %w", path, err)
		}
		in.Files[path] = sum
	}
	verifier, err := os.Executable()
	if err == nil {
		in.VerifierSHA256, err = hashRegularFile(verifier)
	}
	if err != nil {
		return nil, pkg, "verifier_unknown", fmt.Errorf("cannot fingerprint Vergo executable: %w", err)
	}
	in.LeanVersion, in.LeanSHA256, err = leanIdentity()
	if err != nil {
		code := "toolchain_error"
		switch {
		case errors.Is(err, exec.ErrNotFound):
			code = "tool_missing"
		case errors.Is(err, context.DeadlineExceeded):
			code = "timeout"
		}
		return nil, pkg, code, err
	}
	return in, pkg, "", nil
}

// leanMissing is an exec.ErrNotFound that says how to install Lean.
type leanMissing string

func (e leanMissing) Error() string        { return string(e) }
func (e leanMissing) Is(target error) bool { return target == exec.ErrNotFound }

// Use the same pinned Lean selection and isolated cwd as the checker. These
// invocations query tool metadata and do not load a contract or proof.
func leanIdentity() (string, string, error) {
	path, err := lean.Resolve(context.Background())
	if errors.Is(err, lean.ErrMissingToolchain) {
		return "", "", leanMissing(err.Error() + ". Run vergo setup, or elan toolchain install " + lean.Toolchain + ", to install it")
	}
	if errors.Is(err, exec.ErrNotFound) {
		return "", "", leanMissing("Lean " + lean.Version + " is not installed. Run vergo setup to install it, and vergo doctor to check your tools")
	}
	if err != nil {
		return "", "", err
	}
	launcher, err := hashRegularFile(path)
	if err != nil {
		return "", "", err
	}
	ctx, cancel := context.WithTimeout(context.Background(), 15*time.Second)
	defer cancel()
	env := lean.Environment()
	query := func(flag string) (string, error) {
		cmd := exec.CommandContext(ctx, path, flag)
		cmd.Dir, cmd.Env = os.TempDir(), env
		b, err := cmd.Output()
		var exit *exec.ExitError
		if ctx.Err() != nil {
			err = ctx.Err()
		} else if errors.As(err, &exit) {
			// A version manager's launcher says here which version it lacks.
			if why := strings.Join(strings.Fields(string(exit.Stderr)), " "); why != "" {
				err = fmt.Errorf("%w (%.300s)", err, why)
			}
		}
		if err != nil {
			err = fmt.Errorf("%s %s failed: %w. Run vergo setup to install Lean %s for Vergo", path, flag, err, lean.Version)
		}
		return strings.TrimSpace(string(b)), err
	}
	version, err := query("--version")
	if err != nil {
		return "", "", err
	}
	if !lean.MatchesVersion(version) {
		return "", "", fmt.Errorf("expected Lean %s, got %s; run vergo setup to install it next to yours", lean.Version, version)
	}
	prefix, err := query("--print-prefix")
	if err != nil {
		return "", "", err
	}
	if !filepath.IsAbs(prefix) {
		return "", "", fmt.Errorf("%s does not say where its toolchain is. Run vergo setup to install Lean %s for Vergo", path, lean.Version)
	}
	selected, err := hashRegularFile(filepath.Join(prefix, "bin", filepath.Base(path)))
	if err != nil {
		return "", "", fmt.Errorf("cannot fingerprint selected Lean executable: %w", err)
	}
	return version, digest([]byte(launcher + selected)), nil
}

// matchInputs compares a new collection with the inputs saved before
// verification or read from a receipt. A match alone establishes no claim.
// Only status reports the newly resolved package on a mismatch.
func (c *verificationCheck) matchInputs(root string, current *verificationInputs, pkg string, err error) bool {
	samePackage := pkg == c.Package
	if c.Recorded && pkg != "" {
		c.Package = pkg
	}
	if err != nil {
		c.fail("freshness_unknown", "could not recheck inputs: "+relativeDiagnostic(root, err.Error()), "unknown")
		return false
	}
	if samePackage && current != nil && reflect.DeepEqual(current, c.Inputs) && (c.Recorded || c.Status != "inputs_changed") {
		return true
	}
	if c.Recorded {
		c.fail("stale_receipt", "recorded inputs differ from current inputs", "stale")
	} else {
		c.fail("inputs_changed", "verification inputs changed during the run", "stale")
	}
	return false
}

func (p *plannedCheck) recheckLean(root string) {
	c := &p.check
	if c.Inputs == nil {
		return
	}
	err := withVerificationPlatform(c.Platform, func() {
		after, pkg, _, err := p.collect(root)
		if !c.matchInputs(root, after, pkg, err) {
			return
		}
		if c.Status == "missing_results" {
			return
		}
		c.Freshness = "fresh"
		if c.Status == "model_proved" {
			c.Translation, c.Property = "translation_validated", "model_proved"
		}
	})
	if err != nil {
		c.fail("platform_error", err.Error(), "unknown")
	}
}

func (p *plannedCheck) readStatus(root string, receipts *os.Root) {
	c := &p.check
	if receipts == nil {
		c.fail("missing_receipt", "no recorded check", "missing")
		return
	}
	stored, err := readReceipt(receipts, filepath.Base(c.Receipt))
	if errors.Is(err, os.ErrNotExist) {
		c.fail("missing_receipt", "no recorded check", "missing")
		return
	}
	if err != nil || stored.Check.Target != c.Target || stored.Check.Platform != c.Platform {
		c.fail("invalid_receipt", "receipt could not be read or belongs to another check", "unknown")
		return
	}
	prior := stored.Check
	c.Recorded = true
	checkedAt := stored.CheckedAt
	age := int64(time.Since(checkedAt) / time.Second)
	c.CheckedAt, c.AgeSeconds = &checkedAt, &age
	c.Report, c.Completed, c.Inputs = prior.Report, prior.Completed, prior.Inputs
	c.Package = prior.Package
	c.Status, c.ErrorCode, c.Error = prior.Status, prior.ErrorCode, prior.Error
	if prior.Inputs == nil || prior.Freshness == "unknown" {
		c.Freshness = "unknown"
		if passingStatus(c.Engine, prior.Status) {
			c.fail("invalid_receipt", "receipt lacks a complete proof report for these inputs", "unknown")
		}
		return
	}
	// Retain a record of inputs that changed during a proof, even if they
	// were later restored to the recorded fingerprint.
	if prior.Freshness == "stale" {
		c.fail("stale_receipt", "inputs changed during the recorded check", "stale")
		return
	}
	if !p.target.IsPlatformSpecific() {
		p.statusMulti(root, prior)
		return
	}
	err = withVerificationPlatform(c.Platform, func() {
		current, pkg, _, err := p.collect(root)
		if !c.matchInputs(root, current, pkg, err) {
			return
		}
		c.Freshness, c.Eligibility = "fresh", prior.Eligibility
		if prior.Status == "model_proved" {
			if prior.Freshness != "fresh" || !c.hasProof() {
				c.fail("invalid_receipt", "receipt lacks a complete proof report for these inputs", "unknown")
				return
			}
			if err := p.replayReport(); err != nil {
				c.fail("invalid_receipt", relativeDiagnostic(root, err.Error()), "unknown")
				return
			}
			c.Translation, c.Property = "translation_validated", "model_proved"
		}
	})
	if err != nil {
		c.fail("platform_error", err.Error(), "unknown")
	}
}

// Rebuild the entire deterministic part of the report from the selected Go
// sources and proof inputs. This binds synthetic roles, specializations and
// every module (including helpers and Audit) even if someone recomputes the
// receipt's internal digests. It cannot authenticate the original Lean run.
func (p plannedCheck) replayReport() error {
	var a request
	if err := a.parse(p.checkArgs()); err != nil {
		return err
	}
	var recorded map[string]json.RawMessage
	if err := json.Unmarshal(p.check.Report, &recorded); err != nil {
		return err
	}
	// hasProof separately checks the recorded result and Lean version.
	for _, key := range []string{"status", "lean", "diagnostics", "rule_check"} {
		delete(recorded, key)
	}
	return a.execute(io.Discard, func(generated map[string]any) error {
		for _, key := range slices.Sorted(maps.Keys(generated)) {
			expected, err := json.Marshal(generated[key])
			if err != nil {
				return err
			}
			actual, err := json.Marshal(recorded[key])
			if err != nil || recorded[key] == nil || !bytes.Equal(actual, expected) {
				return fmt.Errorf("recorded %s differs from regenerated evidence", key)
			}
		}
		if len(recorded) != len(generated) {
			return errors.New("unexpected fields in recorded proof report")
		}
		return nil
	})
}

func hashRegularFile(path string) (string, error) {
	return hashOpenedFile(os.Open, os.Stat, path)
}

func hashRootFile(root *os.Root, path string) (string, error) {
	return hashOpenedFile(root.Open, root.Stat, path)
}

func hashOpenedFile(open func(string) (*os.File, error), stat func(string) (os.FileInfo, error), path string) (string, error) {
	info, err := stat(path)
	if err != nil {
		return "", err
	}
	if !info.Mode().IsRegular() {
		return "", fmt.Errorf("%s must be a regular file", path)
	}
	f, err := open(path)
	if err != nil {
		return "", err
	}
	defer f.Close()
	actual, err := f.Stat()
	if err != nil || !os.SameFile(info, actual) {
		return "", fmt.Errorf("%s changed while opening", path)
	}
	h := sha256.New()
	if _, err := io.Copy(h, f); err != nil {
		return "", err
	}
	return fmt.Sprintf("%x", h.Sum(nil)), nil
}

func withVerificationPlatform(platform string, fn func()) error {
	goos, goarch, ok := strings.Cut(platform, "/")
	if !ok || goos == "" || goarch == "" {
		return fmt.Errorf("invalid platform %q", platform)
	}
	for _, env := range []struct{ key, value string }{{"GOOS", goos}, {"GOARCH", goarch}} {
		if old, ok := os.LookupEnv(env.key); ok {
			defer os.Setenv(env.key, old)
		} else {
			defer os.Unsetenv(env.key)
		}
		if err := os.Setenv(env.key, env.value); err != nil {
			return err
		}
	}
	fn()
	return nil
}

func openReceipts(root string, create bool) (*os.Root, error) {
	moduleRoot, err := os.OpenRoot(root)
	if err != nil {
		return nil, err
	}
	defer moduleRoot.Close()
	if create {
		if err := moduleRoot.Mkdir(receiptDirectory, 0700); err != nil && !errors.Is(err, os.ErrExist) {
			return nil, err
		}
	}
	info, err := moduleRoot.Lstat(receiptDirectory)
	if err != nil {
		return nil, err
	}
	if !info.IsDir() {
		return nil, fmt.Errorf("%s must be a directory inside the module", receiptDirectory)
	}
	dir, err := moduleRoot.OpenRoot(receiptDirectory)
	if err != nil {
		return nil, err
	}
	actual, err := dir.Stat(".")
	if err != nil || !os.SameFile(info, actual) {
		dir.Close()
		return nil, fmt.Errorf("%s changed while opening receipts", receiptDirectory)
	}
	return dir, nil
}

func writeReceipt(dir *os.Root, c verificationCheck) error {
	name := ".receipt-" + rand.Text()
	f, err := dir.OpenFile(name, os.O_WRONLY|os.O_CREATE|os.O_EXCL, 0600)
	if err != nil {
		return err
	}
	defer dir.Remove(name)
	err = json.NewEncoder(f).Encode(verificationReceipt{Version: 1, CheckedAt: time.Now().UTC(), Check: c})
	closeErr := f.Close()
	if err != nil || closeErr != nil {
		return errors.Join(err, closeErr)
	}
	return dir.Rename(name, filepath.Base(c.Receipt))
}

func readReceipt(dir *os.Root, name string) (verificationReceipt, error) {
	var stored verificationReceipt
	info, err := dir.Lstat(name)
	if err != nil {
		return stored, err
	}
	if !info.Mode().IsRegular() {
		return stored, errors.New("receipt must be a regular file")
	}
	data, err := dir.ReadFile(name)
	if err != nil {
		return stored, err
	}
	err = json.Unmarshal(data, &stored)
	if err == nil && (stored.Version != 1 || stored.CheckedAt.IsZero() || stored.Check.Status == "") {
		err = errors.New("unrecognized receipt format")
	}
	if err == nil && stored.Check.Completed && isLeanEngine(stored.Check.Engine) {
		var engine engineResult
		if json.Unmarshal(stored.Check.Report, &engine) != nil || engine.Action != "check" || engine.Status == "" {
			err = errors.New("receipt lacks a checker report")
		}
	}
	return stored, err
}

func relativeDiagnostic(root, text string) string {
	return strings.ReplaceAll(text, root+string(filepath.Separator), "")
}

// verificationSummary is the detailed text of explain and --full.
func verificationSummary(r verificationReport, statusOnly bool) string {
	var b strings.Builder
	leanOnly := !slices.ContainsFunc(r.Checks, func(c verificationCheck) bool { return !isLeanEngine(c.Engine) })
	switch {
	case statusOnly && leanOnly:
		fmt.Fprintf(&b, "%d of %d checks have current recorded proof evidence (proofs not rerun)\n", r.Passed, r.Required)
	case statusOnly:
		fmt.Fprintf(&b, "%d of %d checks have current recorded evidence (checks not rerun)\n", r.Passed, r.Required)
	case leanOnly:
		fmt.Fprintf(&b, "%d of %d required checks proved (%d completed)\n", r.Passed, r.Required, r.Completed)
	default:
		fmt.Fprintf(&b, "%d of %d required checks passed (%d completed)\n", r.Passed, r.Required, r.Completed)
	}
	for _, c := range r.Checks {
		var engine engineResult
		_ = json.Unmarshal(c.Report, &engine)
		property := c.Contract
		if property == "" {
			property = c.Spec
			if property == "" {
				property = c.Profile
			}
		}
		if c.Engine == engineConformance {
			property = c.Selector + " " + strings.Join(c.Tests, ",")
		}
		fmt.Fprintf(&b, "%s [%s] %s %s", c.Target, c.Platform, property, c.Status)
		if !isLeanEngine(c.Engine) {
			fmt.Fprintf(&b, " (engine %s", c.Engine)
			if c.ClaimTier != "" {
				fmt.Fprintf(&b, ", claim tier %s", c.ClaimTier)
			}
			b.WriteByte(')')
		}
		if c.Property == "model_proved" {
			fmt.Fprintf(&b, " (contract SHA-256 %s)", engine.Contract)
		}
		if c.AgeSeconds != nil {
			fmt.Fprintf(&b, " (%s, %ds old)", c.Freshness, *c.AgeSeconds)
		}
		b.WriteByte('\n')
		for _, rule := range assumptionLines(nil, engine.ModelAssumptions) {
			fmt.Fprintf(&b, "  %s\n", rule)
		}
		if c.ClaimTier != "" && !isLeanEngine(c.Engine) {
			var boundary struct {
				TrustBoundary string `json:"trust_boundary"`
			}
			if json.Unmarshal(c.Report, &boundary) == nil && boundary.TrustBoundary != "" {
				fmt.Fprintf(&b, "  %s\n", boundary.TrustBoundary)
			}
		}
		if c.Engine == engineQuint {
			writeWitnesses(&b, c)
		}
		if c.Engine == engineConformance && c.Freshness == "fresh" {
			writeConformanceScope(&b, c)
		}
		for _, id := range slices.Sorted(maps.Keys(c.LinkStatuses)) {
			fmt.Fprintf(&b, "  linked target %s: %s\n", id, c.LinkStatuses[id])
		}
		if c.Error != "" {
			fmt.Fprintf(&b, "  %s\n", strings.ReplaceAll(strings.TrimLeft(c.Error, " "), "\n", "\n  "))
			if !statusOnly && len(engine.Diagnostics) > 0 {
				d := engine.Diagnostics[0]
				if d.Source != nil {
					d.File, d.Line, d.Column = d.Source.File, d.Source.Line, d.Source.Column
				} else if d.Module == "Proof" {
					fmt.Fprintf(&b, "  Proof file %s\n", c.Proof)
				}
				fmt.Fprintf(&b, "  %s:%d:%d %s\n", d.File, d.Line, d.Column, d.Message)
			}
			fmt.Fprintf(&b, "  Rerun with %s\n", c.Rerun)
		}
		if c.Property == "model_proved" && engine.Interfaces != nil {
			for _, root := range engine.Interfaces.Functions {
				if note := guardScope(root); note != "" {
					fmt.Fprintf(&b, "  %s\n", note)
				}
			}
		}
	}
	return strings.TrimRight(b.String(), "\n")
}
