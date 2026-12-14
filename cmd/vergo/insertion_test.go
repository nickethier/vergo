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

const insertionProof = "../../examples/slices/InsertionSort.proof"
const insertionHelperProof = "../../examples/ordered/Less.proof"

func insertionArgs(pkg, fn string) []string {
	return []string{"-profile", "mutable", "-spec", "insertion", "-pkg", pkg, "-func", fn}
}

func TestMutableInsertionArguments(t *testing.T) {
	base := insertionArgs("slices", "insertionSortOrdered")
	for _, action := range []string{"check", "emit", "obligations", "extract", "validate"} {
		t.Run(action, func(t *testing.T) {
			args := append([]string{action}, base...)
			if action == "check" {
				args = append(args, "-proof", insertionProof)
			}
			var a request
			if err := a.parse(args); err != nil {
				t.Fatal(err)
			}
			err := a.parse(append(args, "-helper-proof", insertionHelperProof))
			if (err == nil) != (action == "check" || action == "emit") {
				t.Fatalf("unexpected helper-proof handling: %v", err)
			}
		})
	}
}

func TestMutableInsertionObligations(t *testing.T) {
	t.Setenv("GOOS", "linux")
	args := insertionArgs("slices", "insertionSortOrdered")
	for _, target := range []struct {
		arch string
		bits int
	}{{"386", 32}, {"amd64", 64}} {
		t.Run(target.arch, func(t *testing.T) {
			t.Setenv("GOARCH", target.arch)
			var p core.Program
			mutableJSON(t, "extract", args, &p)
			if !p.Writable || p.Bits != target.bits || p.Function != "insertionSortOrdered" ||
				len(p.Callees) != 1 || p.Callees[0].Package != "cmp" || p.Callees[0].Function != "Less" ||
				p.Callees[0].Bits != target.bits {
				t.Fatalf("unexpected insertion program: %+v", p)
			}
			var packet struct {
				Status, Helper string
				Modules        map[string]string
				Hashes         map[string]string `json:"module_sha256"`
				Sites          []core.Obligation `json:"obligations"`
				HelperIR       string            `json:"helper_ir_sha256"`
				HelperContract string            `json:"helper_contract_sha256"`
			}
			mutableJSON(t, "obligations", args, &packet)
			kinds := make(map[string]int)
			progressLines := make(map[int]bool)
			for _, site := range packet.Sites {
				if site.Package == "slices" {
					kinds[site.Kind]++
					if site.Location.File != "zsortordered.go" || site.Location.Line == 0 {
						t.Fatalf("missing insertion source location: %+v", site)
					}
					if site.Kind == "progress" {
						progressLines[site.Location.Line] = true
					}
				}
			}
			if packet.Status != "obligations_generated" || packet.Helper != "cmp.Less" ||
				len(packet.HelperIR) != 64 || len(packet.HelperContract) != 64 ||
				len(progressLines) != 2 || kinds["invariant"] < 2 || kinds["write_bounds"] < 2 ||
				kinds["bounds"] == 0 || kinds["frame"] == 0 || kinds["call_precondition"] == 0 ||
				!strings.Contains(packet.Modules["Audit"], "Callee0.Proof.proved") {
				t.Fatalf("incomplete insertion obligations: status=%s helper=%s sites=%v audit=%s",
					packet.Status, packet.Helper, kinds, packet.Modules["Audit"])
			}
			for _, name := range []string{"Model", "Target", "InsertionStep", "InsertionFuel", "Contract", "Audit"} {
				if packet.Modules[name] == "" {
					t.Fatalf("missing obligations module %s", name)
				}
			}
			for name, source := range packet.Modules {
				if packet.Hashes[name] != digest([]byte(source)) {
					t.Fatalf("incorrect module hash for %s", name)
				}
			}
		})
	}
}

func TestMutableInsertionCLI(t *testing.T) {
	if _, err := exec.LookPath("lean"); err != nil {
		t.Skip("Lean required")
	}
	t.Setenv("GOOS", "linux")
	t.Setenv("GOARCH", "amd64")
	args := insertionArgs("slices", "insertionSortOrdered")
	checkArgs := append(args, "-proof", insertionProof)
	var buf bytes.Buffer
	if err := run(append([]string{"check"}, checkArgs...), &buf); err == nil ||
		!strings.Contains(err.Error(), "supply -helper-proof") {
		t.Fatalf("expected a missing-helper error: %v", err)
	}
	for _, arch := range []string{"386", "amd64"} {
		t.Run(arch, func(t *testing.T) {
			t.Setenv("GOARCH", arch)
			var validated report
			mutableJSON(t, "validate", args, &validated)
			if validated.Status != "translation_validated" || len(validated.Certificate) != 64 ||
				validated.Helper != "cmp.Less" {
				t.Fatalf("missing insertion agreement: %+v", validated)
			}
			got := replayCheck(t, "model_proved", append(checkArgs, "-helper-proof", insertionHelperProof)...)
			if got.Certificate != validated.Certificate || len(got.HelperProof) != 64 || got.Helper != "cmp.Less" ||
				got.Translation != "mutable_ir_model_agreement" {
				t.Fatalf("missing insertion certificate: %+v", got)
			}
		})
	}
}

func TestMutableInsertionComparatorMutation(t *testing.T) {
	if _, err := exec.LookPath("lean"); err != nil {
		t.Skip("Lean required")
	}
	proof, err := filepath.Abs(insertionProof)
	if err != nil {
		t.Fatal(err)
	}
	helper, err := filepath.Abs(insertionHelperProof)
	if err != nil {
		t.Fatal(err)
	}
	t.Setenv("GOWORK", "off")
	t.Setenv("GOOS", "linux")
	t.Setenv("GOARCH", "amd64")
	t.Chdir(t.TempDir())

	write := func(name, body string) {
		t.Helper()
		if err := os.WriteFile(name, []byte(body), 0600); err != nil {
			t.Fatal(err)
		}
	}
	write("go.mod", testutil.GoMod("example.org/insertion"))
	const source = `package insertion
import "cmp"
func SortWindow[E cmp.Ordered](items []E, first, last int) {
	for i := first + 1; i < last; i++ {
		for j := i; j > first && cmp.Less(items[j], items[j-1]); j-- {
			items[j], items[j-1] = items[j-1], items[j]
		}
	}
}
`
	write("sort.go", source)
	args := insertionArgs(".", "SortWindow")
	checkArgs := append(args, "-proof", proof, "-helper-proof", helper)
	good := replayCheck(t, "model_proved", checkArgs...)

	write("sort.go", strings.Replace(source, "cmp.Less(items[j], items[j-1])", "cmp.Less(items[j-1], items[j])", 1))
	var validated report
	mutableJSON(t, "validate", args, &validated)
	if validated.Status != "translation_validated" || validated.IR == good.IR ||
		len(validated.Certificate) != 64 || validated.Certificate == good.Certificate || validated.Helper != "cmp.Less" {
		t.Fatalf("expected a distinct validated mutant: %+v", validated)
	}
	bad := replayCheck(t, "unknown", checkArgs...)
	if !slices.ContainsFunc(check.Diagnostics(bad.Diagnostics), func(d check.Diagnostic) bool {
		return filepath.Base(d.File) == "Proof.lean" && d.Severity == "error"
	}) {
		t.Fatalf("expected an algorithm proof failure: %.700s", bad.Diagnostics)
	}

	var model bytes.Buffer
	if err := run(append([]string{"emit"}, args...), &model); err != nil {
		t.Fatal(err)
	}
	model.WriteString(`
theorem checked : Agreement ∧ ¬ Contract.Contract := by
  refine ⟨validated, ?_⟩
  intro spec
  obtain ⟨result, observed, _, sorted, _⟩ := spec [2, 1] 0 2
    (by decide) (by decide) (by decide) (by decide)
  have actual : implementation [2, 1] 0 2 = some [2, 1] := by decide
  change implementation [2, 1] 0 2 = some result at observed
  rw [actual] at observed
  cases observed
  exact (by decide : ¬ ([2, 1] : List Nat).Pairwise (· ≤ ·)) sorted
#print axioms checked
`)
	if _, out, err := check.Run(model.String()); err != nil {
		t.Fatalf("expected a concrete contract refutation: %v %.700s", err, out)
	}
}
