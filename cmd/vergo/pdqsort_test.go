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

func pdqSortArgs(pkg string) []string {
	return []string{"-profile", "mutable", "-spec", "pdqsort", "-pkg", pkg, "-func", "pdqsortOrdered"}
}

func pdqSortProofArgs(t *testing.T) []string {
	t.Helper()
	abs := func(file string) string {
		path, err := filepath.Abs("../../examples/" + file + ".proof")
		if err != nil {
			t.Fatal(err)
		}
		return path
	}
	args := []string{"-proof", abs("slices/PdqSort"), "-helper-proof", "less=" + abs("ordered/Less")}
	for _, helper := range []struct{ spec, file string }{
		{"insertion", "InsertionSort"}, {"heap-sort", "HeapSort"}, {"sift-down", "SiftDown"},
		{"break-patterns", "BreakPatterns"}, {"choose-pivot", "ChoosePivot"}, {"reverse-range", "ReverseRange"},
		{"partial-insertion", "PartialInsertion"}, {"partition-equal", "PartitionEqual"}, {"partition", "Partition"},
	} {
		args = append(args, "-helper-proof", helper.spec+"="+abs("slices/"+helper.file))
	}
	return args
}

func TestPdqSortCLI(t *testing.T) {
	if _, err := exec.LookPath("lean"); err != nil {
		t.Skip("Lean required")
	}
	t.Setenv("GOOS", "linux")
	for _, arch := range []string{"386", "amd64"} {
		t.Run(arch, func(t *testing.T) {
			t.Setenv("GOARCH", arch)
			args := append(pdqSortArgs("slices"), pdqSortProofArgs(t)...)
			var proved map[string]any
			mutableJSON(t, "check", args, &proved)
			const axioms = "'checked' depends on axioms: [propext, Classical.choice, Quot.sound]"
			diagnostics, _ := proved["diagnostics"].(string)
			if proved["status"] != "model_proved" || diagnostics != axioms {
				t.Fatalf("missing audited proof: %v\n%s", proved["status"], diagnostics)
			}
			var packet struct{ Modules map[string]string }
			mutableJSON(t, "obligations", pdqSortArgs("slices"), &packet)
			audit := packet.Modules["Audit"]
			modules, _ := proved["module_sha256"].(map[string]any)
			if !strings.Contains(audit, ": Agreement ∧ Contract.Contract") || !strings.Contains(audit, "Proof.proved") ||
				strings.Count(audit, ".Contract.Contract") != 17 || strings.Count(audit, ".Proof.proved") != 17 ||
				digest([]byte(audit)) != modules["Audit"] {
				t.Fatalf("unexpected audit:\n%s", audit)
			}
			for i := 0; i < 17; i++ {
				for _, suffix := range []string{"contract_sha256", "proof_sha256"} {
					if hash, _ := proved[helperKey(i)+suffix].(string); len(hash) != 64 {
						t.Fatalf("missing helper %d %s", i, suffix)
					}
				}
			}
			t.Log(axioms)
		})
	}
}

func TestPdqSortSourceMutation(t *testing.T) {
	if _, err := exec.LookPath("lean"); err != nil {
		t.Skip("Lean required")
	}
	t.Setenv("GOOS", "linux")
	t.Setenv("GOARCH", "amd64")
	proofArgs := pdqSortProofArgs(t)
	path, err := exec.Command("go", "list", "-f", "{{.Dir}}", "slices").Output()
	if err != nil {
		t.Fatal(err)
	}
	dir := strings.TrimSpace(string(path))
	read := func(name string) string {
		data, err := os.ReadFile(filepath.Join(dir, name))
		if err != nil {
			t.Fatal(err)
		}
		return string(data)
	}
	ordered := read("zsortordered.go")
	const site = "insertionSortOrdered(data, a, b)\n\t\t\treturn"
	if strings.Count(ordered, site) != 1 {
		t.Fatal("missing pdqsort insertion fallback")
	}
	mutant := strings.Replace(ordered, site, "insertionSortOrdered(data, a, b-1)\n\t\t\treturn", 1)
	_, support, ok := strings.Cut(read("sort.go"), "type sortedHint")
	support, _, end := strings.Cut(support, "\n// isNaN")
	if !ok || !end {
		t.Fatal("missing pdqsort support declarations")
	}
	t.Setenv("GOWORK", "off")
	t.Chdir(t.TempDir())
	for file, data := range map[string]string{
		"go.mod":     testutil.GoMod("example.org/pdqmutant"),
		"ordered.go": mutant,
		"support.go": "package slices\nimport \"math/bits\"\ntype sortedHint" + support,
	} {
		if err := os.WriteFile(file, []byte(data), 0600); err != nil {
			t.Fatal(err)
		}
	}
	args := pdqSortArgs(".")
	var validated report
	mutableJSON(t, "validate", args, &validated)
	if validated.Status != "translation_validated" {
		t.Fatalf("mutant did not validate: %s", validated.Status)
	}
	bad := replayCheck(t, "unknown", append(slices.Clone(args), proofArgs...)...)
	if !slices.ContainsFunc(check.Diagnostics(bad.Diagnostics), func(d check.Diagnostic) bool {
		return filepath.Base(d.File) == "Proof.lean" && d.Severity == "error"
	}) {
		t.Fatalf("expected pdqsort proof rejection: %.1200s", bad.Diagnostics)
	}
	var model bytes.Buffer
	if err := run(append([]string{"emit"}, args...), &model); err != nil {
		t.Fatal(err)
	}
	model.WriteString(`
theorem checked : Agreement ∧ ¬ Contract.Contract := by
  refine ⟨validated, ?_⟩
  intro spec
  have observed : implementation [2, 1] (0 : Nat) (2 : Nat) (1 : Nat) = some [2, 1] := by decide
  obtain ⟨result, out, _, sorted, _, _, _⟩ :=
    spec [2, 1] 0 2 1 (by decide) (by decide) (by decide) (by decide)
      (fun impossible => (Nat.lt_irrefl 0 impossible).elim)
  rw [observed, Option.some.injEq] at out
  subst result
  exact (by decide : ¬ ([2, 1].Pairwise (· ≤ ·))) sorted
#print axioms checked
`)
	if _, out, err := check.Run(model.String()); err != nil {
		t.Fatalf("expected a refutation: %v\n%.1200s", err, out)
	}
}
