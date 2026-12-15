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
	"github.com/nickethier/vergo/internal/core"
	"github.com/nickethier/vergo/internal/testutil"
)

const heapProof = "../../examples/slices/HeapSort.proof"

func heapArgs(pkg string) []string {
	return []string{"-profile", "mutable", "-spec", "heap-sort", "-pkg", pkg, "-func", "heapSortOrdered"}
}

func TestMutableHeapSortCLI(t *testing.T) {
	if _, err := exec.LookPath("lean"); err != nil {
		t.Skip("Lean required")
	}
	t.Setenv("GOOS", "linux")
	args := heapArgs("slices")
	for _, target := range []struct {
		arch string
		bits int
	}{{"386", 32}, {"amd64", 64}} {
		t.Run(target.arch, func(t *testing.T) {
			t.Setenv("GOARCH", target.arch)
			var p core.Program
			mutableJSON(t, "extract", args, &p)
			if p.Bits != target.bits || !p.Writable || len(p.Callees) != 1 || !p.Callees[0].Writable ||
				p.Callees[0].Function != "siftDownOrdered" || len(p.Callees[0].Callees) != 1 || p.Callees[0].Callees[0].Package != "cmp" || p.Callees[0].Callees[0].Function != "Less" {
				t.Fatalf("unexpected heap-sort graph: %+v", p)
			}
			var packet struct {
				Status  string
				Modules map[string]string
			}
			mutableJSON(t, "obligations", args, &packet)
			if packet.Status != "obligations_generated" || packet.Modules["Heap"] == "" || packet.Modules["Partition"] == "" {
				t.Fatalf("incomplete obligations: %s, %d modules", packet.Status, len(packet.Modules))
			}
			for _, ns := range []string{"Callee0", "Callee0.Callee0"} {
				if !strings.Contains(packet.Modules["Audit"], ns+".Agreement") || !strings.Contains(packet.Modules["Audit"], ns+".Contract.Contract") {
					t.Fatalf("missing audit for %s: %s", ns, packet.Modules["Audit"])
				}
			}
			var validated report
			mutableJSON(t, "validate", args, &validated)
			proved := replayCheck(t, "model_proved", append(slices.Clone(args), "-proof", heapProof, "-helper-proof", siftProof, "-helper-proof", insertionHelperProof)...)
			if validated.Status != "translation_validated" || len(validated.Certificate) != 64 || proved.Certificate != validated.Certificate ||
				proved.IR != validated.IR || !strings.Contains(proved.Diagnostics, "depends on axioms: [propext, Classical.choice, Quot.sound]") {
				t.Fatalf("missing agreement or proof evidence: %s / %s", validated.Status, proved.Diagnostics)
			}
		})
	}
}

func TestMutableHeapSortExtractionMutation(t *testing.T) {
	if _, err := exec.LookPath("lean"); err != nil {
		t.Skip("Lean required")
	}
	t.Setenv("GOOS", "linux")
	t.Setenv("GOARCH", "amd64")
	var proofArgs []string
	for i, file := range []string{heapProof, siftProof, insertionHelperProof} {
		path, err := filepath.Abs(file)
		if err != nil {
			t.Fatal(err)
		}
		flag := "-helper-proof"
		if i == 0 {
			flag = "-proof"
		}
		proofArgs = append(proofArgs, flag, path)
	}
	dir, err := exec.Command("go", "list", "-f", "{{.Dir}}", "slices").Output()
	if err != nil {
		t.Fatal(err)
	}
	ordered, err := os.ReadFile(filepath.Join(strings.TrimSpace(string(dir)), "zsortordered.go"))
	if err != nil {
		t.Fatal(err)
	}
	decl := func(name string) string {
		t.Helper()
		head := "\nfunc " + name
		_, tail, found := strings.Cut(string(ordered), head)
		body, _, end := strings.Cut(tail, "\n}\n")
		if !found || !end {
			t.Fatalf("missing stdlib declaration %s", name)
		}
		return head + body + "\n}\n"
	}
	original := decl("heapSortOrdered")
	const pop = "for i := hi - 1; i >= 0; i--"
	if strings.Count(original, pop) != 1 {
		t.Fatal("missing pop loop")
	}
	mutant := strings.Replace(original, pop, "for i := hi - 1; i >= 2; i--", 1)
	t.Setenv("GOWORK", "off")
	t.Chdir(t.TempDir())
	for file, data := range map[string]string{
		"go.mod":  testutil.GoMod("example.org/heapmutant"),
		"heap.go": "package heapmutant\nimport \"cmp\"\n" + decl("siftDownOrdered") + mutant,
	} {
		if err := os.WriteFile(file, []byte(data), 0600); err != nil {
			t.Fatal(err)
		}
	}
	args := heapArgs(".")
	var validated report
	mutableJSON(t, "validate", args, &validated)
	if validated.Status != "translation_validated" {
		t.Fatalf("mutant did not validate: %s", validated.Status)
	}
	bad := replayCheck(t, "unknown", append(slices.Clone(args), proofArgs...)...)
	if !slices.ContainsFunc(check.Diagnostics(bad.Diagnostics), func(d check.Diagnostic) bool {
		return filepath.Base(d.File) == "Proof.lean" && d.Severity == "error"
	}) {
		t.Fatalf("expected heap proof rejection: %.1200s", bad.Diagnostics)
	}
	var model bytes.Buffer
	if err := run(append([]string{"emit"}, args...), &model); err != nil {
		t.Fatal(err)
	}
	model.WriteString(`
theorem checked : Agreement ∧ ¬ Contract.Contract := by
  refine ⟨validated, ?_⟩
  intro spec
  have observed : implementation [1, 2] (0 : Nat) (2 : Nat) = some [2, 1] := by decide
  obtain ⟨result, out, _, sorted, _, _, _⟩ :=
    spec [1, 2] 0 2 (by decide) (by decide) (by decide) (by decide)
  rw [observed, Option.some.injEq] at out
  subst result
  exact (by decide : ¬ ([2, 1].Pairwise (· ≤ ·))) sorted
#print axioms checked
`)
	if _, out, err := check.Run(model.String()); err != nil {
		t.Fatalf("expected a refutation: %v\n%.1200s", err, out)
	}
}
