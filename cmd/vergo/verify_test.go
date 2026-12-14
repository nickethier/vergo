package main

import (
	"bytes"
	"encoding/json"
	"errors"
	"io"
	"os"
	"os/exec"
	"path/filepath"
	"runtime"
	"strings"
	"testing"

	"github.com/nickethier/vergo/internal/check"
	"github.com/nickethier/vergo/internal/manifest"
)

const identityContract = "import Model\n\ndef Contract : Prop := ∀ x : Nat, x < 2 ^ 64 → implementation x = x\n"

func verifyFixture(t *testing.T) string {
	t.Helper()
	root := t.TempDir()
	t.Chdir(root)
	t.Setenv("GOWORK", "off")
	t.Setenv("GOFLAGS", "")
	writeVerifyFixture(t, "go.mod", "module example.org/verifyfixture\n\ngo 1.26\n")
	writeVerifyFixture(t, "target.go", `package verifyfixture
import _ "example.org/verifyfixture/dependency"
func Left(x uint64) uint64 { return x }
func Right(x uint64) uint64 { return x }
func Unsupported(x string) string { return x }
`)
	if err := os.Mkdir("dependency", 0700); err != nil {
		t.Fatal(err)
	}
	writeVerifyFixture(t, "dependency/input.go", "package dependency\n")
	writeVerifyFixture(t, "Identity.lean", identityContract)
	writeVerifyFixture(t, "Left.proof", "intro x hx\nrfl\n")
	writeVerifyFixture(t, "Right.proof", "intro x hx\nrfl\n")
	writeVerifyFixture(t, manifest.Filename, `version: 1
platforms: [linux/amd64, linux/386]
targets:
  - name: left
    package: .
    func: Left
    contract: Identity.lean
    proof: Left.proof
  - name: right
    package: .
    func: Right
    contract: Identity.lean
    proof: Right.proof
`)
	return root
}

func writeVerifyFixture(t *testing.T, path, text string) {
	t.Helper()
	if err := os.WriteFile(path, []byte(text), 0600); err != nil {
		t.Fatal(err)
	}
}

func runVerificationJSON(t *testing.T, command string, args ...string) (verificationReport, error) {
	t.Helper()
	var output bytes.Buffer
	err := run(append([]string{command, "--json"}, args...), &output)
	var response struct {
		Version int
		Command string
		Status  string
		Result  verificationReport
	}
	decoder := json.NewDecoder(&output)
	if decodeErr := decoder.Decode(&response); decodeErr != nil || response.Version != 1 || response.Command != command {
		t.Fatalf("decode %s: %v, report %+v, execution %v", command, decodeErr, response, err)
	}
	if (err == nil) != (response.Status == "ok") || decoder.Decode(new(any)) != io.EOF {
		t.Fatalf("unexpected JSON envelope status %q or extra output: %v", response.Status, err)
	}
	return response.Result, err
}

func requireLeanForVerify(t *testing.T) {
	t.Helper()
	if _, err := exec.LookPath("lean"); err != nil {
		t.Skip("Lean 4.22.0 required")
	}
}

func TestModuleFailureClassification(t *testing.T) {
	requireLeanForVerify(t)
	if checkFailureCode(errors.New("boom"), engineResult{}) != "check_error" {
		t.Fatal("plain failure lost check_error")
	}
	if checkFailureCode(errors.New("boom"), engineResult{Lean: "4.22.0"}) != "proof_error" {
		t.Fatal("recorded Lean output lost proof_error")
	}
	if checkFailureCode(errors.New("build inputs changed during verification"), engineResult{Lean: "4.22.0"}) != "inputs_changed" {
		t.Fatal("input change was classified as a proof error")
	}
	audit := check.Module{Name: "Audit", Source: "theorem checked : True := trivial\n#print axioms checked\n"}
	model := check.Module{Name: "Model", Source: "def implementation (x : Nat) := x\n"}
	contract := check.Module{Name: "Contract", Source: "def Contract : Prop := True\n"}
	for _, tc := range []struct {
		name, code string
		modules    []check.Module
	}{
		{"model", "translation_error", []check.Module{{Name: "Model", Source: "not lean\n"}, audit}},
		{"contract", "contract_error", []check.Module{model, {Name: "Contract", Source: "not lean\n"}, audit}},
		{"proof", "proof_error", []check.Module{model, contract, {Name: "Proof", Source: "not lean\n"}, audit}},
	} {
		t.Run(tc.name, func(t *testing.T) {
			version, _, err := check.RunModules(tc.modules)
			var module *check.ModuleError
			if err == nil || !errors.As(err, &module) || module.Unwrap() == nil {
				t.Fatalf("expected a module failure, got %v", err)
			}
			if got := checkFailureCode(err, engineResult{Lean: version}); got != tc.code {
				t.Fatalf("classified %s as %s: %s", module.Name, got, err)
			}
			switch tc.code {
			case "translation_error":
				if module.Name != "Model" {
					t.Fatalf("translation error came from %s", module.Name)
				}
			case "contract_error":
				if module.Name != "Contract" {
					t.Fatalf("contract error came from %s", module.Name)
				}
			default:
				if module.Name == "Model" || module.Name == "Contract" {
					t.Fatalf("proof error came from %s", module.Name)
				}
			}
		})
	}
}

func TestVerificationRejectsBrokenContract(t *testing.T) {
	requireLeanForVerify(t)
	verifyFixture(t)
	writeVerifyFixture(t, "Identity.lean", "this is not a contract\n")
	failed, err := runVerificationJSON(t, "verify", "left")
	if err == nil || failed.Passed != 0 || len(failed.Checks) == 0 {
		t.Fatalf("broken contract was accepted: %+v %v", failed, err)
	}
	for _, c := range failed.Checks {
		if c.ErrorCode != "contract_error" {
			t.Fatalf("%s/%s classified as %s: %s", c.Target, c.Platform, c.ErrorCode, c.Error)
		}
	}
}

func TestVerificationMatrixAndStatus(t *testing.T) {
	requireLeanForVerify(t)
	verifyFixture(t)
	t.Setenv("GOOS", "darwin")
	t.Setenv("GOARCH", "arm64")
	missing, err := runVerificationJSON(t, "status")
	if err == nil || missing.Required != 4 || missing.Completed != 0 || missing.Passed != 0 || missing.Checks[0].Freshness != "missing" {
		t.Fatalf("expected missing receipts: %+v, %v", missing, err)
	}
	if _, err = os.Stat(receiptDirectory); !errors.Is(err, os.ErrNotExist) {
		t.Fatalf("status created %s: %v", receiptDirectory, err)
	}
	r, err := runVerificationJSON(t, "verify")
	if err != nil || r.Required != 4 || r.Completed != 4 || r.Passed != 4 || r.Failed != 0 {
		for _, c := range r.Checks {
			var e engineResult
			_ = json.Unmarshal(c.Report, &e)
			t.Logf("%s %s %s %s %+v", c.Target, c.Platform, c.Status, c.Error, e.Diagnostics)
		}
		t.Fatalf("matrix did not pass: %v", err)
	}
	if os.Getenv("GOOS") != "darwin" || os.Getenv("GOARCH") != "arm64" {
		t.Fatal("verify did not restore the caller's Go build context")
	}
	for i, c := range r.Checks {
		if c.Target != []string{"left", "right"}[i/2] || c.Platform != []string{"linux/amd64", "linux/386"}[i%2] ||
			c.Package != "example.org/verifyfixture" || c.Property != "model_proved" || c.Translation != "translation_validated" ||
			c.Eligibility != "eligible" || c.Freshness != "fresh" || c.Rerun != "vergo verify "+c.Target || !c.hasProof() {
			t.Fatalf("unexpected check %s/%s with status %s: %s", c.Target, c.Platform, c.Status, c.Error)
		}
	}
	fresh, err := runVerificationJSON(t, "status", "left")
	if err != nil || fresh.Required != 2 || fresh.Passed != 2 || fresh.Checks[0].AgeSeconds == nil || fresh.Checks[0].CheckedAt == nil {
		t.Fatalf("expected current recorded proofs: %+v, %v", fresh, err)
	}
	receiptPath := fresh.Checks[0].Receipt
	validReceipt, err := os.ReadFile(receiptPath)
	if err != nil {
		t.Fatal(err)
	}
	var missingReport verificationReceipt
	if err := json.Unmarshal(validReceipt, &missingReport); err != nil {
		t.Fatal(err)
	}
	missingReport.Check.Report = nil
	broken, err := json.Marshal(missingReport)
	if err != nil {
		t.Fatal(err)
	}
	writeVerifyFixture(t, receiptPath, string(broken))
	partial, err := runVerificationJSON(t, "status", "left")
	if err == nil || partial.Passed != 1 || partial.Completed != 1 || partial.Checks[0].ErrorCode != "invalid_receipt" {
		t.Fatalf("a missing checker report produced a complete matrix: %v", err)
	}
	var changedPlan verificationReceipt
	if err := json.Unmarshal(validReceipt, &changedPlan); err != nil {
		t.Fatal(err)
	}
	var raw map[string]json.RawMessage
	if err := json.Unmarshal(changedPlan.Check.Report, &raw); err != nil {
		t.Fatal(err)
	}
	var interfaces renderedInterfaces
	if err := json.Unmarshal(raw["render_interfaces"], &interfaces); err != nil {
		t.Fatal(err)
	}
	interfaces.Functions[0].Binders[0].Value.Width++
	raw["render_interfaces"], err = json.Marshal(interfaces)
	if err != nil {
		t.Fatal(err)
	}
	changedPlan.Check.Report, err = json.Marshal(raw)
	if err != nil {
		t.Fatal(err)
	}
	broken, err = json.Marshal(changedPlan)
	if err != nil {
		t.Fatal(err)
	}
	writeVerifyFixture(t, receiptPath, string(broken))
	partial, err = runVerificationJSON(t, "status", "left")
	if err == nil || partial.Passed != 1 || partial.Checks[0].ErrorCode != "invalid_receipt" {
		t.Fatalf("a changed rendering plan produced a complete matrix: %v", err)
	}
	writeVerifyFixture(t, receiptPath, string(validReceipt))
	writeVerifyFixture(t, "Identity.lean", identityContract+"-- edited shared contract\n")
	stale, err := runVerificationJSON(t, "status")
	if err == nil || stale.Passed != 0 || stale.Completed != 4 {
		t.Fatalf("shared contract edit did not invalidate evidence: %v", err)
	}
	for _, c := range stale.Checks {
		if c.Freshness != "stale" || c.Property == "model_proved" || len(c.Report) == 0 {
			t.Fatalf("lost stale evidence for %s/%s", c.Target, c.Platform)
		}
	}
	writeVerifyFixture(t, "Identity.lean", identityContract)
	writeVerifyFixture(t, "dependency/input.go", "package dependency\nconst Updated = true\n")
	stale, err = runVerificationJSON(t, "status")
	if err == nil || stale.Passed != 0 || stale.Checks[0].Freshness != "stale" {
		t.Fatalf("dependency edit did not invalidate evidence: %v", err)
	}
	writeVerifyFixture(t, "Left.proof", "skip\n")
	failed, err := runVerificationJSON(t, "verify", "left")
	if err == nil || failed.Passed != 0 || failed.Completed != 2 || failed.Required != 2 {
		t.Fatalf("incomplete proof did not fail both checks: %v", err)
	}
	for _, c := range failed.Checks {
		var e engineResult
		if c.ErrorCode != "proof_error" || json.Unmarshal(c.Report, &e) != nil || len(e.Diagnostics) == 0 || len(e.Diagnostics[0].Goals) == 0 {
			t.Fatalf("missing proof goals for %s (%s): %s", c.Platform, c.ErrorCode, c.Error)
		}
	}
	last, err := runVerificationJSON(t, "status", "left")
	if err == nil || last.Passed != 0 || last.Checks[0].Status != "proof_error" || last.Checks[0].Freshness != "fresh" {
		t.Fatalf("expected a current failure receipt: %v", err)
	}
}

func TestVerificationMissingLeanAndSelection(t *testing.T) {
	verifyFixture(t)
	goPath, err := exec.LookPath("go")
	if err != nil {
		t.Fatal(err)
	}
	goDir := filepath.Dir(goPath)
	if _, err := os.Stat(filepath.Join(goDir, "lean")); err == nil {
		t.Skip("Go and Lean share a tool directory")
	}
	t.Setenv("PATH", goDir)
	r, err := runVerificationJSON(t, "verify", "right")
	if err == nil || r.Required != 2 || r.Completed != 0 || r.Passed != 0 {
		t.Fatalf("missing Lean produced a successful or complete report: %v", err)
	}
	for _, c := range r.Checks {
		if c.Target != "right" || c.ErrorCode != "tool_missing" || !strings.Contains(c.Error, "vergo doctor") {
			t.Fatalf("expected Lean setup error for right/%s, got %s: %s", c.Platform, c.ErrorCode, c.Error)
		}
	}
	if _, err := runVerificationJSON(t, "verify", "unknown"); err == nil {
		t.Fatal("unknown target produced success")
	}
	writeVerifyFixture(t, manifest.Filename, "version: 1\nplatforms: [linux/amd64]\ntargets: []\n")
	if _, err := runVerificationJSON(t, "verify"); err == nil {
		t.Fatal("empty matrix produced success")
	}
}

func TestVerificationDetectsEditDuringLaterProof(t *testing.T) {
	if runtime.GOOS == "windows" || runtime.GOOS == "plan9" {
		t.Skip("requires a shell launcher")
	}
	requireLeanForVerify(t)
	lean, err := exec.LookPath("lean")
	if err != nil {
		t.Fatal(err)
	}
	root := verifyFixture(t)
	bin := t.TempDir()
	launcher := `#!/bin/sh
if [ "$GOARCH" = 386 ] && [ "$2" = Audit.lean ]; then
  printf '\n// concurrent change\n' >> "$VERGO_TEST_INPUT"
fi
exec "$VERGO_TEST_LEAN" "$@"
`
	if err := os.WriteFile(filepath.Join(bin, "lean"), []byte(launcher), 0700); err != nil {
		t.Fatal(err)
	}
	t.Setenv("VERGO_TEST_INPUT", filepath.Join(root, "dependency", "input.go"))
	t.Setenv("VERGO_TEST_LEAN", lean)
	t.Setenv("PATH", bin+string(os.PathListSeparator)+os.Getenv("PATH"))
	r, err := runVerificationJSON(t, "verify", "left")
	if err == nil || r.Passed != 0 || r.Required != 2 || r.Completed != 2 {
		t.Fatalf("edit during later proof produced a successful matrix: %v", err)
	}
	for _, c := range r.Checks {
		if c.ErrorCode != "inputs_changed" || c.Freshness != "stale" || c.Property == "model_proved" {
			t.Fatalf("expected stale build on %s, got %s: %s", c.Platform, c.ErrorCode, c.Error)
		}
	}
}

func TestVerificationRejectsSymlinkReceiptDirectory(t *testing.T) {
	verifyFixture(t)
	out := t.TempDir()
	if err := os.Symlink(out, receiptDirectory); err != nil {
		t.Skipf("symlinks unavailable: %v", err)
	}
	if _, err := runVerificationJSON(t, "verify"); err == nil {
		t.Fatal("accepted symlink receipt directory")
	}
	files, err := os.ReadDir(out)
	if err != nil || len(files) != 0 {
		t.Fatalf("verification wrote outside its receipt directory: %v %v", files, err)
	}
}

func TestVerificationRejectsInputOutsideModule(t *testing.T) {
	verifyFixture(t)
	out := t.TempDir()
	writeVerifyFixture(t, filepath.Join(out, "Left.proof"), "intro x hx\nrfl\n")
	if err := os.Symlink(out, "external"); err != nil {
		t.Skipf("symlinks unavailable: %v", err)
	}
	file, err := os.ReadFile(manifest.Filename)
	if err != nil {
		t.Fatal(err)
	}
	writeVerifyFixture(t, manifest.Filename, strings.ReplaceAll(string(file), "proof: Left.proof", "proof: external/Left.proof"))
	r, err := runVerificationJSON(t, "verify", "left")
	if err == nil || r.Passed != 0 || r.Completed != 0 {
		t.Fatalf("ran proof outside the module: %v", err)
	}
	for _, c := range r.Checks {
		if c.ErrorCode != "input_error" || !strings.Contains(c.Error, "external/Left.proof") {
			t.Fatalf("expected module-relative proof error, got %s: %s", c.ErrorCode, c.Error)
		}
	}
}

func TestVerificationBuiltInContractWithNamedHelper(t *testing.T) {
	requireLeanForVerify(t)
	root := t.TempDir()
	for _, name := range []string{"helper.go", "LowerBoundHelper.proof", "Midpoint.proof"} {
		data, err := os.ReadFile(filepath.Join("..", "..", "examples", "search", name))
		if err != nil {
			t.Fatal(err)
		}
		writeVerifyFixture(t, filepath.Join(root, name), string(data))
	}
	t.Chdir(root)
	t.Setenv("GOWORK", "off")
	writeVerifyFixture(t, "go.mod", "module example.org/search\n\ngo 1.26\n")
	writeVerifyFixture(t, manifest.Filename, `version: 1
platforms: [linux/386]
targets:
  - name: search
    package: .
    func: LowerBoundHelper
    profile: lower-bound
    proof: LowerBoundHelper.proof
    helper_proofs: [midpoint=Midpoint.proof]
`)
	r, err := runVerificationJSON(t, "verify")
	if err != nil || r.Required != 1 || r.Completed != 1 || r.Passed != 1 {
		for _, c := range r.Checks {
			t.Logf("%s %s", c.Status, c.Error)
		}
		t.Fatalf("built-in contract failed: %v", err)
	}
	if r.Checks[0].Inputs.Files["Midpoint.proof"] == "" || !r.Checks[0].hasProof() {
		t.Fatal("receipt omitted checked helper inputs")
	}
	writeVerifyFixture(t, "Midpoint.proof", "skip\n")
	r, err = runVerificationJSON(t, "status")
	if err == nil || r.Passed != 0 || r.Checks[0].Freshness != "stale" {
		t.Fatalf("helper proof edit did not make proof stale: %v", err)
	}
}

// Check the native decision independently of the verifier running its own proof.
func TestAllPassed(t *testing.T) {
	for counts, want := range map[verificationCounts]bool{
		{}: false,
		{Required: -1, Completed: -1, Passed: -1}:         false,
		{Required: 1, Completed: 1, Passed: 1}:            true,
		{Required: 2, Completed: 1, Passed: 2}:            false,
		{Required: 2, Completed: 2, Passed: 1, Failed: 1}: false,
		{Required: 2, Completed: 2, Passed: 2, Failed: 1}: false,
		{Required: 2, Completed: 2, Passed: 3}:            false,
	} {
		if counts.allPassed() != want {
			t.Errorf("allPassed(%+v), want %v", counts, want)
		}
	}
}
