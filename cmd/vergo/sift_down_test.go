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

const siftProof = "../../examples/slices/SiftDown.proof"

func siftArgs(pkg string) []string {
	return []string{"-profile", "mutable", "-spec", "sift-down", "-pkg", pkg, "-func", "siftDownOrdered"}
}

func TestMutableSiftDownCLI(t *testing.T) {
	if _, err := exec.LookPath("lean"); err != nil {
		t.Skip("Lean required")
	}
	t.Setenv("GOOS", "linux")
	args := siftArgs("slices")
	for _, target := range []struct {
		arch string
		bits int
	}{{"386", 32}, {"amd64", 64}} {
		t.Run(target.arch, func(t *testing.T) {
			t.Setenv("GOARCH", target.arch)
			var p core.Program
			mutableJSON(t, "extract", args, &p)
			if p.Bits != target.bits || !p.Writable || !slices.Equal(p.Inputs, []string{"[]uint64", "int", "int", "int"}) ||
				!slices.Equal(p.Results, []string{"[]uint64"}) || len(p.Callees) != 1 || p.Callees[0].Package != "cmp" || p.Callees[0].Function != "Less" {
				t.Fatalf("unexpected target: %+v", p)
			}
			var packet struct {
				Status  string
				Modules map[string]string
				Sites   []core.Obligation `json:"obligations"`
			}
			mutableJSON(t, "obligations", args, &packet)
			if packet.Status != "obligations_generated" || packet.Modules["Heap"] == "" || packet.Modules["Partition"] == "" {
				t.Fatalf("incomplete obligations: %s, %d modules", packet.Status, len(packet.Modules))
			}
			kinds := make(map[string]bool)
			for _, site := range packet.Sites {
				if site.Package != "slices" {
					continue
				}
				if site.Location.File != "zsortordered.go" || site.Location.Line == 0 {
					t.Fatalf("missing source location: %+v", site)
				}
				kinds[site.Kind] = true
			}
			for _, kind := range []string{"arithmetic", "bounds", "write_bounds", "frame", "progress", "call_precondition"} {
				if !kinds[kind] {
					t.Errorf("missing %s obligation", kind)
				}
			}
			var validated report
			mutableJSON(t, "validate", args, &validated)
			proved := replayCheck(t, "model_proved", append(slices.Clone(args), "-proof", siftProof, "-helper-proof", insertionHelperProof)...)
			if validated.Status != "translation_validated" || proved.IR != validated.IR || len(validated.Certificate) != 64 ||
				proved.Certificate != validated.Certificate || proved.Helper != "cmp.Less" ||
				!strings.Contains(proved.Diagnostics, "depends on axioms: [propext, Classical.choice, Quot.sound]") {
				t.Fatalf("missing agreement or proof evidence: %s / %s", validated.Status, proved.Diagnostics)
			}
		})
	}
}

func TestMutableSiftDownSiblingMutation(t *testing.T) {
	if _, err := exec.LookPath("lean"); err != nil {
		t.Skip("Lean required")
	}
	t.Setenv("GOOS", "linux")
	t.Setenv("GOARCH", "amd64")
	proof, err := filepath.Abs(siftProof)
	if err != nil {
		t.Fatal(err)
	}
	helper, err := filepath.Abs(insertionHelperProof)
	if err != nil {
		t.Fatal(err)
	}
	dir, err := exec.Command("go", "list", "-f", "{{.Dir}}", "slices").Output()
	if err != nil {
		t.Fatal(err)
	}
	ordered, err := os.ReadFile(filepath.Join(strings.TrimSpace(string(dir)), "zsortordered.go"))
	if err != nil {
		t.Fatal(err)
	}
	const decl = "\nfunc siftDownOrdered"
	const sibling = "cmp.Less(data[first+child], data[first+child+1])"
	_, tail, found := strings.Cut(string(ordered), decl)
	body, _, ended := strings.Cut(tail, "\n}\n")
	if !found || !ended || strings.Count(body, sibling) != 1 {
		t.Fatal("expected the stdlib sibling comparison")
	}
	mutated := strings.Replace(body, sibling, "cmp.Less(data[first+child+1], data[first+child])", 1)
	t.Setenv("GOWORK", "off")
	t.Chdir(t.TempDir())
	for file, data := range map[string]string{
		"go.mod":  testutil.GoMod("example.org/siftmutant"),
		"sift.go": "package siftmutant\nimport \"cmp\"\n" + decl + mutated + "\n}\n",
	} {
		if err := os.WriteFile(file, []byte(data), 0600); err != nil {
			t.Fatal(err)
		}
	}
	args := siftArgs(".")
	var validated report
	mutableJSON(t, "validate", args, &validated)
	if validated.Status != "translation_validated" || len(validated.Certificate) != 64 {
		t.Fatalf("mutant did not validate: %s", validated.Status)
	}
	bad := replayCheck(t, "unknown", append(slices.Clone(args), "-proof", proof, "-helper-proof", helper)...)
	if !slices.ContainsFunc(check.Diagnostics(bad.Diagnostics), func(d check.Diagnostic) bool {
		return filepath.Base(d.File) == "Proof.lean" && d.Severity == "error"
	}) {
		t.Fatalf("expected a proof failure: %.700s", bad.Diagnostics)
	}
	var model bytes.Buffer
	if err := run(append([]string{"emit"}, args...), &model); err != nil {
		t.Fatal(err)
	}
	model.WriteString(`
theorem checked : Agreement ∧ ¬ Contract.Contract := by
  refine ⟨validated, ?_⟩
  intro spec
  have below : M4.Heap.Below [1, 2, 3] 0 3 0 := by
    intro k c hk _ edge hc
    unfold M4.Heap.Child M4.Heap.left at edge
    omega
  have observed : implementation [1, 2, 3] (0 : Nat) (3 : Nat) (0 : Nat) = some [2, 1, 3] := by decide
  obtain ⟨result, out, _, _, _, _, heap⟩ :=
    spec [1, 2, 3] 0 3 0 (by decide) (by decide) (by decide) (by decide) below
  rw [observed, Option.some.injEq] at out
  subst result
  have bad := heap 0 2 (by decide) (by decide) (Or.inr rfl) (by decide)
  exact (by decide : ¬ (3 ≤ 2)) bad
#print axioms checked
`)
	if _, out, err := check.Run(model.String()); err != nil {
		t.Fatalf("expected a refutation: %v\n%.1200s", err, out)
	}
}
