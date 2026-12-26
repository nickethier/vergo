package main

import (
	"bytes"
	"encoding/json"
	"io/fs"
	"os"
	"os/exec"
	"path/filepath"
	"strconv"
	"strings"
	"testing"

	"github.com/nickethier/vergo/internal/check"
	"github.com/nickethier/vergo/internal/core"
	"github.com/nickethier/vergo/internal/manifest"
)

type conformanceSuite struct {
	Name string `yaml:"name"`
	// Features lists the Go features the suite's candidates exercise.
	Features   []core.Feature         `yaml:"features"`
	Packages   []conformancePackage   `yaml:"packages"`
	Challenges []conformanceChallenge `yaml:"challenges"`
}

type conformancePackage struct {
	Path       string               `yaml:"path"`
	Candidates []string             `yaml:"candidates"`
	Blockers   []conformanceBlocker `yaml:"blockers"`
}

type conformanceBlocker struct {
	Selector string       `yaml:"selector"`
	Code     string       `yaml:"code"`
	Feature  core.Feature `yaml:"feature"`
}

type conformanceChallenge struct {
	Name    string  `yaml:"name"`
	Package string  `yaml:"package"`
	Target  string  `yaml:"target"`
	Func    string  `yaml:"func"`
	File    string  `yaml:"file"`
	Old     string  `yaml:"old"`
	New     *string `yaml:"new"` // An explicit empty replacement deletes the matched text.
	Witness string  `yaml:"witness"`
}

type conformanceScanOutput struct {
	Status string `json:"status"`
	Result struct {
		Stats struct {
			LoadErrors int `json:"load_errors"`
		} `json:"stats"`
		Packages []struct {
			Package string `json:"package"`
			IntBits int    `json:"int_bits"`
			Symbols []struct {
				Selector string `json:"selector"`
				Status   string `json:"status"`
				Blocker  *struct {
					Code    string `json:"code"`
					Feature string `json:"feature"`
					Message string `json:"message"`
				} `json:"blocker"`
			} `json:"symbols"`
		} `json:"packages"`
	} `json:"result"`
}

type conformanceCheckRow struct {
	Target      string       `json:"target"`
	Package     string       `json:"package"`
	Function    string       `json:"function"`
	Platform    string       `json:"platform"`
	Translation string       `json:"translation"`
	Property    string       `json:"property"`
	Freshness   string       `json:"freshness"`
	Error       string       `json:"error"`
	ErrorCode   string       `json:"error_code"`
	Report      engineResult `json:"report"`
}

type conformanceVerifyOutput struct {
	Status string `json:"status"`
	Result struct {
		Checks []conformanceCheckRow `json:"checks"`
	} `json:"result"`
}

func TestConformance(t *testing.T) {
	suites, err := filepath.Glob("../../testdata/conformance/*/suite.yaml")
	if err != nil {
		t.Fatal(err)
	}
	if len(suites) == 0 {
		t.Fatal("no conformance suites found under testdata/conformance")
	}
	inventory := readInventory(t, "../../testdata/conformance/inventory")
	if len(inventory) != len(suites) {
		t.Fatalf("discovered %d suites, expected %d from inventory", len(suites), len(inventory))
	}
	for _, suitePath := range suites {
		var suite conformanceSuite
		readConformance(t, suitePath, &suite)
		suiteDir := filepath.Dir(suitePath)
		if suite.Name != filepath.Base(suiteDir) {
			t.Fatalf("%s: mismatched suite ID %q", suitePath, suite.Name)
		}
		file, err := manifest.Load(suiteDir)
		if err != nil {
			t.Fatal(err)
		}
		coverage, ok := inventory[suite.Name]
		if !ok {
			t.Fatalf("%s: no inventory file for this suite", suitePath)
		}
		if err := reconcileSuite(suite, file, coverage); err != nil {
			t.Fatalf("%s: %v", suitePath, err)
		}
		t.Run(suite.Name, func(t *testing.T) {
			t.Run("scan", func(t *testing.T) {
				runConformanceScan(t, suiteDir, suite)
			})
			t.Run("verify_and_challenges", func(t *testing.T) {
				if _, err := exec.LookPath("lean"); err != nil {
					t.Skip("Lean required")
				}
				runConformanceVerifyAndChallenges(t, suiteDir, suite, file)
			})
		})
	}
}

// readInventory reads one file per suite, named after the suite.
func readInventory(t *testing.T, dir string) map[string]map[string]targetCoverage {
	t.Helper()
	entries, err := os.ReadDir(dir)
	if err != nil {
		t.Fatal(err)
	}
	inventory := map[string]map[string]targetCoverage{}
	for _, entry := range entries {
		suite, ok := strings.CutSuffix(entry.Name(), ".yaml")
		if !ok {
			t.Fatalf("%s: unexpected file %s", dir, entry.Name())
		}
		var targets map[string]targetCoverage
		readConformance(t, filepath.Join(dir, entry.Name()), &targets)
		inventory[suite] = targets
	}
	return inventory
}

func runConformanceScan(t *testing.T, suiteDir string, suite conformanceSuite) {
	t.Helper()
	absDir, err := filepath.Abs(suiteDir)
	if err != nil {
		t.Fatal(err)
	}
	t.Setenv("GOWORK", "off")
	t.Setenv("GOOS", "linux")

	widths := map[string]int{"386": 32, "amd64": 64}
	for _, arch := range []string{"386", "amd64"} {
		t.Run(arch, func(t *testing.T) {
			t.Setenv("GOARCH", arch)
			t.Chdir(absDir)
			var buf bytes.Buffer
			if err := run([]string{"scan", "--json", "./..."}, &buf); err != nil {
				t.Fatalf("scan failed: %v\n%s", err, buf.String())
			}
			var out conformanceScanOutput
			if err := json.Unmarshal(buf.Bytes(), &out); err != nil {
				t.Fatalf("decode scan output: %v\n%s", err, buf.String())
			}
			if out.Status != "ok" || out.Result.Stats.LoadErrors != 0 {
				t.Fatalf("scan status=%q load_errors=%d", out.Status, out.Result.Stats.LoadErrors)
			}

			type scanned struct{ status, code, feature string }
			gotPkgs := make(map[string]map[string]scanned)
			for _, pkg := range out.Result.Packages {
				if pkg.IntBits != widths[arch] {
					t.Fatalf("%s: int_bits=%d, want %d", pkg.Package, pkg.IntBits, widths[arch])
				}
				syms := make(map[string]scanned)
				for _, sym := range pkg.Symbols {
					got := scanned{status: sym.Status}
					if sym.Blocker != nil {
						got.code, got.feature = sym.Blocker.Code, sym.Blocker.Feature
					}
					syms[sym.Selector] = got
				}
				gotPkgs[pkg.Package] = syms
			}

			for _, wantPkg := range suite.Packages {
				syms, ok := gotPkgs[wantPkg.Path]
				if !ok {
					t.Fatalf("missing scanned package %q", wantPkg.Path)
				}
				for _, cand := range wantPkg.Candidates {
					got, ok := syms[cand]
					if !ok || got.status != "candidate" {
						t.Errorf("%s.%s: got %+v, want candidate", wantPkg.Path, cand, got)
					}
				}
				for _, blk := range wantPkg.Blockers {
					got, ok := syms[blk.Selector]
					if !ok || got.status != "blocked" {
						t.Errorf("%s.%s: got %+v, want blocked", wantPkg.Path, blk.Selector, got)
					} else if blk.Code != "" && got.code != blk.Code {
						t.Errorf("%s.%s: blocker code=%q, want %q", wantPkg.Path, blk.Selector, got.code, blk.Code)
					} else if got.feature == "" || got.feature != string(blk.Feature) {
						t.Errorf("%s.%s: blocker feature=%q, want %q", wantPkg.Path, blk.Selector, got.feature, blk.Feature)
					}
				}
			}
		})
	}
}

func runConformanceVerifyAndChallenges(t *testing.T, suiteDir string, suite conformanceSuite, file *manifest.File) {
	t.Helper()
	t.Setenv("GOWORK", "off")
	t.Setenv("GOOS", "linux")
	t.Setenv("GOARCH", "amd64")

	base := filepath.Join(t.TempDir(), "baseline")
	copyDir(t, suiteDir, base)

	// 1. Verify all targets in vergo.yaml and confirm fresh status.
	for _, cmd := range []string{"verify", "status"} {
		type key struct{ target, platform string }
		missing := make(map[key]bool)
		for _, target := range file.Targets {
			for _, platform := range []string{"linux/386", "linux/amd64"} {
				missing[key{target.Name, platform}] = true
			}
		}
		out := runConformanceJSON(t, base, []string{cmd, "--json", "--full"}, true)
		if out.Status != "ok" || len(out.Result.Checks) == 0 {
			t.Fatalf("%s: unexpected status=%q checks=%d", cmd, out.Status, len(out.Result.Checks))
		}
		for _, row := range out.Result.Checks {
			k := key{row.Target, row.Platform}
			if !missing[k] {
				t.Fatalf("%s: unexpected or duplicate check %+v", cmd, k)
			}
			delete(missing, k)
			if row.Translation != "translation_validated" || row.Property != "model_proved" || row.Freshness != "fresh" {
				t.Errorf("%s %s [%s]: got translation=%q property=%q freshness=%q err=%q",
					cmd, row.Target, row.Platform, row.Translation, row.Property, row.Freshness, row.Error)
			}
		}
		if len(missing) != 0 {
			t.Fatalf("%s: missing checks %v", cmd, missing)
		}
	}

	// 2. Run each mutation challenge against a copy of the verified baseline.
	for _, ch := range suite.Challenges {
		t.Run("challenge/"+ch.Name, func(t *testing.T) {
			work := t.TempDir()
			copyDir(t, base, work)

			targetFile := filepath.Join(work, ch.File)
			raw, err := os.ReadFile(targetFile)
			if err != nil {
				t.Fatal(err)
			}
			src := string(raw)
			if strings.Count(src, ch.Old) != 1 {
				t.Fatalf("%s: expected 1 occurrence of %q in %s, found %d", ch.Name, ch.Old, ch.File, strings.Count(src, ch.Old))
			}
			// Require the same witness to distinguish the original and the mutant.
			pkgDir := filepath.Dir(targetFile)
			pkgName := packageClause(t, src)
			witnessSrc := "package " + pkgName + "\n" +
				"import (\"testing\"; \"os\")\n" +
				"func conformanceWitness() (ok bool) {\n" +
				"\tdefer func() { if recover() != nil { ok = false } }()\n" +
				"\t" + ch.Witness + "\n" +
				"}\n" +
				"func TestConformanceWitness(t *testing.T) {\n" +
				"\tif conformanceWitness() != (os.Getenv(\"VERGO_EXPECT_ORIGINAL\") == \"true\") { t.Fatal(\"unexpected witness result\") }\n" +
				"}\n"
			witnessFile := filepath.Join(pkgDir, "conformance_witness_test.go")
			if err := os.WriteFile(witnessFile, []byte(witnessSrc), 0600); err != nil {
				t.Fatal(err)
			}
			checkWitness := func(original bool) {
				t.Helper()
				for _, arch := range []string{"386", "amd64"} {
					cmd := exec.Command("go", "test", "-count=1", "-v", "-run", "^TestConformanceWitness$", ".")
					cmd.Dir = pkgDir
					cmd.Env = append(os.Environ(), "GOOS=linux", "GOARCH="+arch, "GOWORK=off", "VERGO_EXPECT_ORIGINAL="+strconv.FormatBool(original))
					if out, err := cmd.CombinedOutput(); err != nil || !bytes.Contains(out, []byte("--- PASS: TestConformanceWitness (")) {
						t.Fatalf("%s/%s: native witness (original=%t): %v\n%s", ch.Name, arch, original, err, out)
					}
				}
			}
			checkWitness(true)
			if err := os.WriteFile(targetFile, []byte(strings.Replace(src, ch.Old, *ch.New, 1)), 0600); err != nil {
				t.Fatal(err)
			}
			checkWitness(false)
			if err := os.Remove(witnessFile); err != nil {
				t.Fatal(err)
			}

			// status must mark the mutated target's receipts stale on both widths.
			statusOut := runConformanceJSON(t, work, []string{"status", "--json", "--full", ch.Target}, false)
			for _, row := range challengeRows(t, ch, statusOut) {
				if row.Freshness != "stale" {
					t.Errorf("%s [%s]: expected stale status after mutation, got %q", ch.Name, row.Platform, row.Freshness)
				}
			}

			// Translation agreement must still validate on the mutated Go code on both widths.
			for _, arch := range []string{"386", "amd64"} {
				t.Setenv("GOARCH", arch)
				t.Chdir(work)
				var validated report
				mutableJSON(t, "validate", []string{"-profile", "auto", "-pkg", ch.Package, "-func", ch.Func}, &validated)
				if validated.Status != "translation_validated" {
					t.Errorf("%s [%s]: expected translation_validated on mutant, got %q", ch.Name, arch, validated.Status)
				}
			}
			t.Setenv("GOARCH", "amd64")

			// verify must reject the frozen contract on both widths.
			verifyOut := runConformanceJSON(t, work, []string{"verify", "--json", "--full", ch.Target}, false)
			if verifyOut.Status == "ok" {
				t.Fatalf("%s: expected mutated verify to fail", ch.Name)
			}
			for _, row := range challengeRows(t, ch, verifyOut) {
				if row.Property == "model_proved" {
					t.Errorf("%s [%s]: frozen contract accepted mutated implementation", ch.Name, row.Platform)
				} else if !proofRejection(row) {
					t.Errorf("%s [%s]: inconclusive mutation (infrastructure or unrelated failure): %s %s %+v", ch.Name, row.Platform, row.ErrorCode, row.Error, row.Report.Diagnostics)
				}
			}
		})
	}
}

func challengeRows(t *testing.T, ch conformanceChallenge, out conformanceVerifyOutput) []conformanceCheckRow {
	t.Helper()
	rows := out.Result.Checks
	missing := map[string]bool{"linux/386": true, "linux/amd64": true}
	for _, row := range rows {
		if row.Target != ch.Target || row.Function != ch.Func || row.Package != ch.Package || !missing[row.Platform] {
			t.Fatalf("%s: unexpected or duplicate check %s %s.%s [%s]", ch.Name, row.Target, row.Package, row.Function, row.Platform)
		}
		delete(missing, row.Platform)
	}
	if len(missing) > 0 {
		t.Fatalf("%s: missing platforms %v", ch.Name, missing)
	}
	return rows
}

func TestConformanceProofRejection(t *testing.T) {
	row := conformanceCheckRow{ErrorCode: "proof_error", Error: "Lean module Proof failed: exit status 1"}
	if proofRejection(row) {
		t.Fatal("missing diagnostics counted as a proof rejection")
	}
	row.Report.Diagnostics = []check.Diagnostic{{Severity: "error", Module: "Proof", Message: "unsolved goals"}}
	if !proofRejection(row) {
		t.Fatal("missed genuine proof rejection")
	}
	for _, bad := range []check.Diagnostic{
		{Severity: "error", Module: "Proof", Message: "(deterministic) timeout"},
		{Severity: "error", Module: "Proof", Message: "unknown identifier 'typo'"},
		{Severity: "error", Module: "Proof", Message: "unexpected token ')'; expected term"},
		{Severity: "error", Module: "Proof", Message: "object file 'Contract.olean' of module Contract does not exist"},
		{Severity: "error", Module: "Model", Message: "unsolved goals"},
	} {
		row.Report.Diagnostics = append(row.Report.Diagnostics[:1], bad)
		if proofRejection(row) {
			t.Errorf("counted unrelated failure %+v", bad)
		}
	}
	row.Report.Diagnostics = row.Report.Diagnostics[:1]
	row.ErrorCode = "timeout"
	if proofRejection(row) {
		t.Fatal("counted host timeout")
	}
}

// Rejecting a frozen proof is distinct from a verifier failure. Proof in
// a filename, a process exit alone or a timeout cannot count as evidence.
// This checks observable diagnostics only. The independent native witness
// remains essential even when the proof script fails to elaborate.
func proofRejection(row conformanceCheckRow) bool {
	if row.ErrorCode != "proof_error" || row.Error != "Lean module Proof failed: exit status 1" {
		return false
	}
	rejected := false
	for _, d := range row.Report.Diagnostics {
		if d.Severity != "error" {
			continue
		}
		if d.Module != "Proof" || d.Message == "" {
			return false
		}
		// Lean can exit normally with a resource diagnostic before the host timeout.
		msg := strings.ToLower(d.Message)
		for _, failure := range []string{
			"timeout", "maximum recursion depth", "out of memory", "stack overflow", "deep recursion",
			"unknown identifier", "unknown constant", "unknown module", "unknown package", "object file",
			"unexpected token", "unexpected identifier", "unexpected end of input", "syntax error",
		} {
			if strings.Contains(msg, failure) {
				return false
			}
		}
		rejected = true
	}
	return rejected
}

func runConformanceJSON(t *testing.T, dir string, args []string, requireSuccess bool) conformanceVerifyOutput {
	t.Helper()
	t.Chdir(dir)
	var buf bytes.Buffer
	err := run(args, &buf)
	if requireSuccess && err != nil {
		t.Fatalf("%v failed: %v\n%s", args, err, buf.String())
	}
	var out conformanceVerifyOutput
	if jerr := json.Unmarshal(buf.Bytes(), &out); jerr != nil {
		t.Fatalf("decode %v: %v\n%s", args, jerr, buf.String())
	}
	return out
}

func copyDir(t *testing.T, src, dst string) {
	t.Helper()
	err := filepath.WalkDir(src, func(path string, d fs.DirEntry, err error) error {
		if err != nil {
			return err
		}
		rel, err := filepath.Rel(src, path)
		if err != nil {
			return err
		}
		target := filepath.Join(dst, rel)
		if d.IsDir() {
			return os.MkdirAll(target, 0700)
		}
		data, err := os.ReadFile(path)
		if err != nil {
			return err
		}
		return os.WriteFile(target, data, 0600)
	})
	if err != nil {
		t.Fatal(err)
	}
}

func packageClause(t *testing.T, src string) string {
	t.Helper()
	for line := range strings.SplitSeq(src, "\n") {
		line = strings.TrimSpace(line)
		if after, ok := strings.CutPrefix(line, "package "); ok {
			fields := strings.Fields(after)
			if len(fields) > 0 {
				return fields[0]
			}
		}
	}
	t.Fatal("missing package clause in challenge source")
	return ""
}
