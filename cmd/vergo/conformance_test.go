package main

import (
	"bytes"
	"encoding/json"
	"io/fs"
	"os"
	"os/exec"
	"path/filepath"
	"slices"
	"strconv"
	"strings"
	"testing"

	"github.com/nickethier/vergo/internal/manifest"
	"go.yaml.in/yaml/v3"
)

type conformanceSuite struct {
	Name       string                 `yaml:"name"`
	Packages   []conformancePackage   `yaml:"packages"`
	Challenges []conformanceChallenge `yaml:"challenges"`
}

type conformancePackage struct {
	Path       string               `yaml:"path"`
	Candidates []string             `yaml:"candidates"`
	Blockers   []conformanceBlocker `yaml:"blockers"`
}

type conformanceBlocker struct {
	Selector string `yaml:"selector"`
	Code     string `yaml:"code"`
}

type conformanceChallenge struct {
	Name    string `yaml:"name"`
	Package string `yaml:"package"`
	Target  string `yaml:"target"`
	Func    string `yaml:"func"`
	File    string `yaml:"file"`
	Old     string `yaml:"old"`
	New     string `yaml:"new"`
	Witness string `yaml:"witness"`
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
					Message string `json:"message"`
				} `json:"blocker"`
			} `json:"symbols"`
		} `json:"packages"`
	} `json:"result"`
}

type conformanceCheckRow struct {
	Target      string `json:"target"`
	Package     string `json:"package"`
	Function    string `json:"function"`
	Platform    string `json:"platform"`
	Translation string `json:"translation"`
	Property    string `json:"property"`
	Freshness   string `json:"freshness"`
	Error       string `json:"error"`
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
	slices.Sort(suites)

	for _, suitePath := range suites {
		data, err := os.ReadFile(suitePath)
		if err != nil {
			t.Fatal(err)
		}
		var suite conformanceSuite
		if err := yaml.Unmarshal(data, &suite); err != nil {
			t.Fatalf("%s: %v", suitePath, err)
		}
		suiteDir := filepath.Dir(suitePath)
		t.Run(suite.Name, func(t *testing.T) {
			t.Run("scan", func(t *testing.T) {
				runConformanceScan(t, suiteDir, suite)
			})
			t.Run("verify_and_challenges", func(t *testing.T) {
				if _, err := exec.LookPath("lean"); err != nil {
					t.Skip("Lean required")
				}
				runConformanceVerifyAndChallenges(t, suiteDir, suite)
			})
		})
	}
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

			gotPkgs := make(map[string]map[string]struct{ status, code string })
			for _, pkg := range out.Result.Packages {
				if pkg.IntBits != widths[arch] {
					t.Fatalf("%s: int_bits=%d, want %d", pkg.Package, pkg.IntBits, widths[arch])
				}
				syms := make(map[string]struct{ status, code string })
				for _, sym := range pkg.Symbols {
					code := ""
					if sym.Blocker != nil {
						code = sym.Blocker.Code
					}
					syms[sym.Selector] = struct{ status, code string }{sym.Status, code}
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
					}
				}
			}
		})
	}
}

func runConformanceVerifyAndChallenges(t *testing.T, suiteDir string, suite conformanceSuite) {
	t.Helper()
	t.Setenv("GOWORK", "off")
	t.Setenv("GOOS", "linux")
	t.Setenv("GOARCH", "amd64")

	base := filepath.Join(t.TempDir(), "baseline")
	copyDir(t, suiteDir, base)

	// 1. Verify all targets in vergo.yaml and confirm fresh status.
	file, err := manifest.Load(base)
	if err != nil {
		t.Fatal(err)
	}
	for _, cmd := range []string{"verify", "status"} {
		type key struct{ target, platform string }
		missing := make(map[key]bool)
		for _, target := range file.Targets {
			for _, platform := range []string{"linux/386", "linux/amd64"} {
				missing[key{target.Name, platform}] = true
			}
		}
		out := runConformanceJSON(t, base, []string{cmd, "--json"}, true)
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
			work := filepath.Join(t.TempDir(), ch.Name)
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
					cmd := exec.Command("go", "test", "-count=1", "-run", "^TestConformanceWitness$", ".")
					cmd.Dir = pkgDir
					cmd.Env = append(os.Environ(), "GOOS=linux", "GOARCH="+arch, "GOWORK=off", "VERGO_EXPECT_ORIGINAL="+strconv.FormatBool(original))
					if out, err := cmd.CombinedOutput(); err != nil {
						t.Fatalf("%s/%s: native witness (original=%t): %v\n%s", ch.Name, arch, original, err, out)
					}
				}
			}
			checkWitness(true)
			if err := os.WriteFile(targetFile, []byte(strings.Replace(src, ch.Old, ch.New, 1)), 0600); err != nil {
				t.Fatal(err)
			}
			checkWitness(false)
			if err := os.Remove(witnessFile); err != nil {
				t.Fatal(err)
			}

			// status must mark the mutated target's receipts stale on both widths.
			statusOut := runConformanceJSON(t, work, []string{"status", "--json", ch.Target}, false)
			staleCount := 0
			for _, row := range statusOut.Result.Checks {
				if row.Target == ch.Target {
					if row.Freshness != "stale" {
						t.Errorf("%s [%s]: expected stale status after mutation, got %q", ch.Name, row.Platform, row.Freshness)
					}
					staleCount++
				}
			}
			if staleCount != 2 {
				t.Fatalf("%s: expected 2 stale platform checks for target %q, got %d", ch.Name, ch.Target, staleCount)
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
			verifyOut := runConformanceJSON(t, work, []string{"verify", "--json", ch.Target}, false)
			if verifyOut.Status == "ok" {
				t.Fatalf("%s: expected mutated verify to fail", ch.Name)
			}
			rejected := 0
			for _, row := range verifyOut.Result.Checks {
				if row.Target == ch.Target {
					if row.Property == "model_proved" {
						t.Errorf("%s [%s]: frozen contract accepted mutated implementation", ch.Name, row.Platform)
					}
					if !strings.Contains(row.Error, "Proof") {
						t.Errorf("%s [%s]: expected Proof failure diagnostic, got %q", ch.Name, row.Platform, row.Error)
					}
					rejected++
				}
			}
			if rejected != 2 {
				t.Fatalf("%s: expected 2 rejected platform checks for target %q, got %d", ch.Name, ch.Target, rejected)
			}
		})
	}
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
