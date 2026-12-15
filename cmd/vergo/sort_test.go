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
	"time"

	"github.com/nickethier/vergo/internal/check"
	"github.com/nickethier/vergo/internal/testutil"
)

func sortArgs(pkg string) []string {
	return []string{"-profile", "mutable", "-spec", "sort", "-pkg", pkg, "-func", "Sort"}
}

func sortProofArgs(t *testing.T) []string {
	t.Helper()
	path, err := filepath.Abs("../../examples/slices/Sort.proof")
	if err != nil {
		t.Fatal(err)
	}
	pdq := pdqSortProofArgs(t)
	return append([]string{"-proof", path, "-helper-proof", "pdqsort=" + pdq[1]}, pdq[2:]...)
}

func TestSortCLI(t *testing.T) {
	if _, err := exec.LookPath("lean"); err != nil {
		t.Skip("Lean required")
	}
	t.Setenv("GOOS", "linux")
	for _, arch := range []string{"386", "amd64"} {
		t.Run(arch, func(t *testing.T) {
			t.Setenv("GOARCH", arch)
			args := sortArgs("slices")
			var validated report
			mutableJSON(t, "validate", args, &validated)
			if validated.Status != "translation_validated" {
				t.Fatalf("validate status: %q", validated.Status)
			}
			var packet struct {
				Status  string
				Modules map[string]string
			}
			mutableJSON(t, "obligations", args, &packet)
			if packet.Status != "obligations_generated" || !strings.Contains(packet.Modules["Contract"], "2 * xs.length < Target.intLimit") {
				t.Fatal("missing public Sort obligations")
			}
			started := time.Now()
			var proved map[string]any
			mutableJSON(t, "check", append(args, sortProofArgs(t)...), &proved)
			const axioms = "'checked' depends on axioms: [propext, Classical.choice, Quot.sound]"
			if proved["status"] != "model_proved" || proved["diagnostics"] != axioms {
				t.Fatalf("check: %v\n%v", proved["status"], proved["diagnostics"])
			}
			t.Logf("check: %s; %s", time.Since(started).Round(time.Millisecond), axioms)
			audit := packet.Modules["Audit"]
			modules, _ := proved["module_sha256"].(map[string]any)
			if digest([]byte(audit)) != modules["Audit"] || strings.Count(audit, ".validated") != 39 ||
				strings.Count(audit, ".Contract.Contract") != 18 || strings.Count(audit, ".Proof.proved") != 18 ||
				!strings.Contains(audit, " Callee1.Proof.proved,") {
				t.Fatalf("unexpected audit:\n%s", audit)
			}
			for _, binding := range []string{"Callee0", "Callee0.Callee0", "Callee0.Callee1", "Callee1"} {
				if !strings.Contains(audit, " ∧ "+binding+".Agreement") || !strings.Contains(audit, " "+binding+".validated,") {
					t.Errorf("missing agreement audit for %s", binding)
				}
			}
			for i := 0; i < 18; i++ {
				for _, field := range []string{"ir_sha256", "contract_sha256", "proof_sha256"} {
					if hash, _ := proved[helperKey(i)+field].(string); len(hash) != 64 {
						t.Errorf("missing helper %d %s", i, field)
					}
				}
			}
		})
	}
}

func TestSortSourceMutation(t *testing.T) {
	if _, err := exec.LookPath("lean"); err != nil {
		t.Skip("Lean required")
	}
	t.Setenv("GOOS", "linux")
	t.Setenv("GOARCH", "amd64")
	proofArgs := sortProofArgs(t)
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
	source := read("sort.go")
	public, _, ok := strings.Cut(source, "\n// SortFunc sorts")
	_, support, found := strings.Cut(source, "type sortedHint")
	support, _, end := strings.Cut(support, "\n// isNaN")
	const site = "pdqsortOrdered(x, 0, n, bits.Len(uint(n)))"
	if !ok || !found || !end || strings.Count(public, site) != 1 {
		t.Fatal("missing Sort call site or support declarations")
	}
	mutant := strings.Replace(public, site, "pdqsortOrdered(x, 1, n, bits.Len(uint(n)))", 1)
	t.Setenv("GOWORK", "off")
	t.Chdir(t.TempDir())
	for file, data := range map[string]string{
		"go.mod":     testutil.GoMod("example.org/sortmutant"),
		"ordered.go": read("zsortordered.go"),
		"sort.go":    mutant + "\ntype sortedHint" + support,
	} {
		if err := os.WriteFile(file, []byte(data), 0600); err != nil {
			t.Fatal(err)
		}
	}
	args := sortArgs(".")
	var validated report
	mutableJSON(t, "validate", args, &validated)
	if validated.Status != "translation_validated" {
		t.Fatalf("mutant did not validate: %s", validated.Status)
	}
	bad := replayCheck(t, "unknown", append(slices.Clone(args), proofArgs...)...)
	if !slices.ContainsFunc(check.Diagnostics(bad.Diagnostics), func(d check.Diagnostic) bool {
		return filepath.Base(d.File) == "Proof.lean" && d.Severity == "error"
	}) {
		t.Fatalf("expected Sort proof rejection: %.1200s", bad.Diagnostics)
	}
	var model bytes.Buffer
	if err := run(append([]string{"emit"}, args...), &model); err != nil {
		t.Fatal(err)
	}
	model.WriteString(`
theorem checked : Agreement ∧ ¬ Contract.Contract := by
  refine ⟨validated, ?_⟩
  intro spec
  have observed : implementation [2, 1] = some [2, 1] := by decide
  obtain ⟨result, out, _, sorted, _⟩ := spec [2, 1] (by decide)
  rw [observed, Option.some.injEq] at out
  subst result
  exact (by decide : ¬ ([2, 1].Pairwise (· ≤ ·))) sorted
#print axioms checked
`)
	if _, out, err := check.Run(model.String()); err != nil {
		t.Fatalf("mutant counterexample: %v\n%.4000s", err, out)
	}
}
