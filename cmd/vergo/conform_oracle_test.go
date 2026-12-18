package main

import (
	"bytes"
	"encoding/json"
	"errors"
	"os"
	"path/filepath"
	"strings"
	"testing"
)

func TestConformOracle(t *testing.T) {
	requireLeanForVerify(t)
	root := t.TempDir()
	if err := os.CopyFS(root, os.DirFS("../../testdata/module")); err != nil {
		t.Fatal(err)
	}
	t.Chdir(root)
	t.Setenv("GOWORK", "off")
	const path = "verify/TakeOracle.lean"
	sample := func(wantErr error) sampleReport {
		t.Helper()
		var b bytes.Buffer
		err := run([]string{"conform", "-target", "take", "-samples", "4", "-oracle", path, "--json"}, &b)
		if !errors.Is(err, wantErr) {
			t.Fatal(err, b.String())
		}
		var out struct{ Result []sampleReport }
		if err := json.Unmarshal(b.Bytes(), &out); err != nil || len(out.Result) != 1 {
			t.Fatal(err, b.String())
		}
		r := out.Result[0]
		if r.Oracle == nil || r.Oracle.ProofLink != "missing" || r.Oracle.Refinement != "unchecked" || r.Oracle.SHA256 == "" || r.Oracle.Checked != 4 || r.Mismatched != 0 {
			t.Fatal(b.String())
		}
		return r
	}
	r := sample(nil)
	if r.Status != "passed" || r.Oracle.Status != "passed" {
		t.Fatal(r)
	}
	// Introduce the same off-by-one error in both executions by translating
	// the modified Go function. The independent specification is unchanged.
	data, err := os.ReadFile("quota.go")
	if err != nil {
		t.Fatal(err)
	}
	writeVerifyFixture(t, "quota.go", strings.Replace(string(data), "n > q.Remaining", "n >= q.Remaining", 1))
	bad := sample(errDivergence)
	if bad.Status != "oracle_violation" || bad.Oracle.SharedViolations != 2 || bad.Oracle.Status != "violated" || bad.Oracle.FirstBackend != "both" || bad.Oracle.SHA256 != r.Oracle.SHA256 || bad.Oracle.First.Case.ID != "1" {
		t.Fatal(bad.Oracle)
	}
}

func TestConformOracleRejectsExternalFile(t *testing.T) {
	r := oracleReport{Path: filepath.Join(t.TempDir(), "untrusted.lean")}
	if err := r.load(t.TempDir()); err == nil || !strings.Contains(err.Error(), "module-relative") {
		t.Fatal(err)
	}
}
