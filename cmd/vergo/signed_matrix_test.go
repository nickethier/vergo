package main

import (
	"bytes"
	"encoding/json"
	"fmt"
	"os"
	"os/exec"
	"slices"
	"strings"
	"testing"
)

func TestSignedMatrixModule(t *testing.T) {
	if _, err := exec.LookPath("lean"); err != nil {
		t.Skip("Lean required")
	}
	root := t.TempDir()
	if err := os.CopyFS(root, os.DirFS("../../testdata/signed")); err != nil {
		t.Fatal(err)
	}
	t.Chdir(root)
	t.Setenv("GOWORK", "off")
	report := func(code string, args ...string) verificationReport {
		t.Helper()
		var got verificationReport
		raw := moduleJSON(t, code, args...)
		if err := json.Unmarshal(raw, &got); err != nil {
			t.Fatalf("%v: %v", args, err)
		}
		return got
	}
	for _, command := range []string{"verify", "status"} {
		got := report("", command)
		if got.Required != 8 || got.Passed != 8 || got.Completed != 8 {
			for _, c := range got.Checks {
				t.Logf("%s %s: %s %s", c.Target, c.Platform, c.Status, c.Error)
			}
			t.Fatalf("%s: %+v", command, got.verificationCounts)
		}
	}
	for _, tc := range []struct {
		arch   string
		bits   int
		lo, hi string
	}{
		{"386", 32, "-2147483648", "2147483647"},
		{"amd64", 64, "-9223372036854775808", "9223372036854775807"},
	} {
		t.Run(tc.arch, func(t *testing.T) {
			t.Setenv("GOOS", "linux")
			t.Setenv("GOARCH", tc.arch)
			binderDomain := func(name, goType, lo, hi string) string {
				return fmt.Sprintf("%s is a Go %s represented as Int. Its modeled range is %s ≤ %s ≤ %s.", name, goType, lo, name, hi)
			}
			for _, target := range []struct {
				name, signature string
				domains         []string
			}{
				{"matrix-free", "(required completed passed : Int) : Bool", []string{
					binderDomain("required", "int", tc.lo, tc.hi),
					binderDomain("completed", "int", tc.lo, tc.hi),
					binderDomain("passed", "int", tc.lo, tc.hi),
				}},
				{".:Widen", "(r i l : Int) : Bool × Bool × Bool", []string{
					binderDomain("r", "int32", "-2147483648", "2147483647"),
					binderDomain("i", "int", tc.lo, tc.hi),
					binderDomain("l", "int64", "-9223372036854775808", "9223372036854775807"),
				}},
			} {
				var got authorReport
				raw := moduleJSON(t, "", "explain", target.name)
				if err := json.Unmarshal(raw, &got); err != nil || got.IntBits != tc.bits ||
					got.LeanSignature != "def implementation "+target.signature ||
					!slices.Equal(got.DomainAssumptions, target.domains) {
					t.Fatalf("explain %s expected %v: %v %s", target.name, target.domains, err, raw)
				}
			}
		})
	}
	file := readAuthorTestFile(t, root, "signed.go")
	original := "required > 0 && completed == required && passed == required"
	rewritten := strings.Replace(file, original, "required > 0 && completed == required && helper.EqualCount(passed, required)", 1)
	if rewritten == file {
		t.Fatal("missing original matrix predicate")
	}
	writeAuthorTestFile(t, root, "signed.go", rewritten)
	stale := report("evidence_incomplete", "status", "matrix-free")
	if stale.Required != 2 || len(stale.Checks) != 2 ||
		slices.ContainsFunc(stale.Checks, func(c verificationCheck) bool { return c.Freshness != "stale" }) {
		t.Fatalf("expected stale receipts after source rewrite: %+v", stale)
	}
	if got := report("", "verify", "matrix-free"); got.Passed != 2 {
		t.Fatalf("equivalent cross-package rewrite: %+v", got)
	}
	writeAuthorTestFile(t, root, "signed.go", strings.Replace(rewritten, "required > 0", "required >= 0", 1))
	failed := report("verification_failed", "verify", "matrix-free")
	if failed.Required != 2 || failed.Passed != 0 {
		t.Fatalf("admitted zero was not rejected: %+v", failed)
	}
	for _, c := range failed.Checks {
		if c.Status != "proof_error" {
			t.Fatalf("zero mutant failed before proof on %s: %+v", c.Platform, c)
		}
	}
	for _, arch := range []string{"amd64", "386"} {
		t.Run("zero/"+arch, func(t *testing.T) {
			t.Setenv("GOOS", "linux")
			t.Setenv("GOARCH", arch)
			var translation bytes.Buffer
			err := run([]string{"validate", "-profile", "auto", "-func", "matrixPassed"}, &translation)
			var checked struct{ Status string }
			if decodeErr := json.Unmarshal(translation.Bytes(), &checked); err != nil || decodeErr != nil || checked.Status != "translation_validated" {
				t.Fatalf("mutant translation: %v %v %.500s", err, decodeErr, translation.String())
			}
			native := exec.Command("go", "test", "-count=1", "-run", "^TestNativeOracle$", "-v", ".")
			out, err := native.CombinedOutput()
			if err != nil || !strings.Contains(string(out), `"Function":"matrixPassed","Args":[0,0,0],"Flag":0,"Want":[1]`) {
				t.Fatalf("native all-zero witness: %v\n%.500s", err, out)
			}
		})
	}
}
