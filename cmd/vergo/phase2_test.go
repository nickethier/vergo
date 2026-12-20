package main

import (
	"bytes"
	"encoding/json"
	"os"
	"os/exec"
	"path/filepath"
	"strings"
	"testing"

	"github.com/nickethier/vergo/internal/check"
	"github.com/nickethier/vergo/internal/testutil"
)

type report struct {
	Status, Diagnostics, Translation, Helper string
	Certificate                              string `json:"certificate_sha256"`
	HelperProof                              string `json:"helper_proof_sha256"`
	IR                                       string `json:"ir_sha256"`
	Build                                    struct{ Digest string }
}

func replayCheck(t *testing.T, status string, args ...string) report {
	t.Helper()
	var buf bytes.Buffer
	err := run(append([]string{"check"}, args...), &buf)
	var got report
	if e := json.Unmarshal(buf.Bytes(), &got); e != nil || got.Status != status || (err == nil) != (status == "model_proved") {
		t.Fatalf("%v: %v %v %s", args, err, e, buf.String())
	}
	return got
}

func TestByteJSONContract(t *testing.T) {
	spec, _ := jsonContract(check.Contract{Inputs: []string{"uint8"}, Post: "out < 256"}, "byte-loop", "", nil)
	if strings.Contains(spec, "prefixSum") || !strings.Contains(spec, "∃ out, implementation x0 = some out ∧ (out < 256)") {
		t.Fatalf("expected a successful byte result without example definitions: %s", spec)
	}
}

func TestByteCLI(t *testing.T) {
	if _, err := exec.LookPath("lean"); err != nil {
		t.Skip("Lean required")
	}
	const sum = "../../examples/sum"
	for _, tc := range []struct{ profile, translation string }{
		{"auto", "ir_model_agreement"},
		{"byte-loop", "byte_ir_model_agreement"},
	} {
		t.Run(tc.profile, func(t *testing.T) {
			args := []string{"-profile", tc.profile, "-contract", sum + "/Sum8.lean", "-proof", sum + "/Sum8Proof.lean"}
			ok := replayCheck(t, "model_proved", append(args, "-pkg", sum, "-func", "Sum8")...)
			if ok.Translation != tc.translation || len(ok.Certificate) != 64 {
				t.Fatal("missing certificate", ok)
			}
			bad := replayCheck(t, "unknown", append(args, "-pkg", "../../internal/core/testdata/bytecases", "-func", "DropLast")...)
			if bad.Translation != "" || bad.Certificate == ok.Certificate || !strings.Contains(bad.Diagnostics, "error:") {
				t.Fatal("expected failed proof of mutant", bad)
			}
		})
	}
}

func TestComposedCLI(t *testing.T) {
	if _, err := exec.LookPath("lean"); err != nil {
		t.Skip("Lean required")
	}
	// Keep the caller and proof files fixed while changing the helper body.
	dir := t.TempDir()
	write := func(name string, data []byte) {
		t.Helper()
		if err := os.WriteFile(filepath.Join(dir, name), data, 0600); err != nil {
			t.Fatal(err)
		}
	}
	write("go.mod", []byte(testutil.GoMod("example.org/compose")))
	for _, name := range []string{"helper.go", "LowerBoundHelper.proof", "Midpoint.proof"} {
		data, e := os.ReadFile("../../examples/search/" + name)
		if e != nil {
			t.Fatal(e)
		}
		write(name, data)
	}
	t.Chdir(dir)
	t.Setenv("GOWORK", "off")
	args := []string{"-profile", "lower-bound", "-func", "LowerBoundHelper", "-proof", "LowerBoundHelper.proof"}
	replayCheck(t, "unknown", args...)
	args = append(args, "-helper-proof", "Midpoint.proof")
	ok := replayCheck(t, "model_proved", args...)
	if ok.Helper != "Midpoint" || len(ok.HelperProof) != 64 {
		t.Fatal("missing helper evidence", ok)
	}
	code, e := os.ReadFile("helper.go")
	if e != nil {
		t.Fatal(e)
	}
	write("helper.go", bytes.Replace(code, []byte("/2"), []byte("/3"), 1))
	broken := replayCheck(t, "unknown", args...)
	if broken.Build.Digest == ok.Build.Digest || broken.IR == ok.IR || !strings.Contains(broken.Diagnostics, "error:") {
		t.Fatal("helper change failed to invalidate caller", broken)
	}
}

// Even a defective algorithm can be translated faithfully. The two statuses
// must never collapse into the same success claim.
func TestTranslationOnly(t *testing.T) {
	if _, err := exec.LookPath("lean"); err != nil {
		t.Skip("Lean required")
	}
	args := []string{"validate", "-profile", "byte-loop", "-pkg", "../../internal/core/testdata/bytecases", "-func", "DropLast"}
	var buf bytes.Buffer
	if err := run(args, &buf); err != nil {
		t.Fatalf("%v %s", err, buf.String())
	}
	var got report
	if e := json.Unmarshal(buf.Bytes(), &got); e != nil || got.Status != "translation_validated" || len(got.Certificate) != 64 || got.Translation != "byte_ir_model_agreement" {
		t.Fatalf("%v %s", e, buf.String())
	}
	if run(append(args, "-proof", "invalid"), &buf) == nil {
		t.Fatal("validate accepted an algorithm proof")
	}
}
