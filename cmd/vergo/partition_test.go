//go:build stdlib

package main

import (
	"bytes"
	"os"
	"os/exec"
	"path/filepath"
	"slices"
	"strings"
	"testing"

	"github.com/nickethier/vergo/internal/check"
	"github.com/nickethier/vergo/internal/testutil"
)

const partitionProof = "../../examples/slices/Partition.proof"

func TestMutablePartitionCLI(t *testing.T) {
	testMutablePartitionCLI(t, "partition", "partitionOrdered", partitionProof,
		[]string{"int", "bool", "[]uint64"}, "Ordinary")
}

func TestMutablePartitionFlagMutation(t *testing.T) {
	if _, err := exec.LookPath("lean"); err != nil {
		t.Skip("Lean required")
	}
	proof, err := filepath.Abs(partitionProof)
	if err != nil {
		t.Fatal(err)
	}
	helper, err := filepath.Abs(partitionHelperProof)
	if err != nil {
		t.Fatal(err)
	}
	t.Setenv("GOOS", "linux")
	t.Setenv("GOARCH", "amd64")

	// Use the exact standard library body as the source for the flag mutation.
	slicesDir, err := exec.Command("go", "list", "-f", "{{.Dir}}", "slices").Output()
	if err != nil {
		t.Fatal(err)
	}
	stdlib, err := os.ReadFile(filepath.Join(strings.TrimSpace(string(slicesDir)), "zsortordered.go"))
	if err != nil {
		t.Fatal(err)
	}
	const declaration = "\nfunc partitionOrdered"
	_, tail, found := strings.Cut(string(stdlib), declaration)
	body, _, ended := strings.Cut(tail, "\n}\n")
	if !found || !ended || strings.Count(body, "return j, true") != 1 {
		t.Fatal("expected a partitionOrdered body with one true return")
	}
	source := "package partition\n\nimport \"cmp\"\n" + declaration + body + "\n}\n"

	t.Setenv("GOWORK", "off")
	t.Chdir(t.TempDir())
	write := func(name, body string) {
		t.Helper()
		if err := os.WriteFile(name, []byte(body), 0600); err != nil {
			t.Fatal(err)
		}
	}
	write("go.mod", testutil.GoMod("example.org/partition"))
	args := []string{"-profile", "mutable", "-spec", "partition", "-pkg", ".", "-func", "partitionOrdered"}
	checkArgs := append(slices.Clone(args), "-proof", proof, "-helper-proof", helper)
	write("partition.go", source)
	original := replayCheck(t, "model_proved", checkArgs...)

	write("partition.go", strings.Replace(source, "return j, true", "return j, false", 1))
	var validated report
	mutableJSON(t, "validate", args, &validated)
	if validated.Status != "translation_validated" || validated.IR == original.IR ||
		len(validated.Certificate) != 64 || validated.Certificate == original.Certificate || validated.Helper != "cmp.Less" {
		t.Fatalf("expected a distinct validated mutant: %+v", validated)
	}
	bad := replayCheck(t, "unknown", checkArgs...)
	if !slices.ContainsFunc(check.Diagnostics(bad.Diagnostics), func(d check.Diagnostic) bool {
		return filepath.Base(d.File) == "Proof.lean" && d.Severity == "error"
	}) {
		t.Fatalf("expected a partition proof failure: %.700s", bad.Diagnostics)
	}

	var model bytes.Buffer
	if err := run(append([]string{"emit"}, args...), &model); err != nil {
		t.Fatal(err)
	}
	model.WriteString(`
theorem checked : Agreement ∧ ¬ Contract.Contract := by
  refine ⟨validated, ?_⟩
  intro spec
  obtain ⟨mid, flag, result, observed, _, _, _, _, _, _, _, _, _, flagIff, _⟩ :=
    spec [1] 0 1 0 (by decide) (by decide) (by decide) (by decide)
  have actual : implementation [1] 0 1 0 = some (0, false, [1]) := by decide
  change implementation [1] 0 1 0 = some ((mid : Int), flag, result) at observed
  rw [actual] at observed
  have hflag := congrArg (fun out : Int × Bool × List Nat => out.2.1) (Option.some.inj observed)
  change false = flag at hflag
  have ready : M4.Ordinary.Ready (M4.Partition.swap [1] 0 0) 0 1 (M4.Partition.read [1] 0) := by
    intro k l hk hkl hl _
    omega
  exact Bool.noConfusion (hflag.trans (flagIff.mpr ready))
#print axioms checked
`)
	if _, out, err := check.Run(model.String()); err != nil {
		t.Fatalf("expected a concrete flag refutation: %v %.700s", err, out)
	}
}
