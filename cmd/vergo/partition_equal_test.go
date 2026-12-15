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

const partitionEqualProof = "../../examples/slices/PartitionEqual.proof"
const partitionHelperProof = "../../examples/ordered/Less.proof"

func partitionEqualArgs(pkg, fn string) []string {
	return []string{"-profile", "mutable", "-spec", "partition-equal", "-pkg", pkg, "-func", fn}
}

func TestMutablePartitionEqualCLI(t *testing.T) {
	testMutablePartitionCLI(t, "partition-equal", "partitionEqualOrdered", partitionEqualProof,
		[]string{"int", "[]uint64"})
}

func testMutablePartitionCLI(t *testing.T, kind, function, proof string, results []string, support ...string) {
	t.Helper()
	if _, err := exec.LookPath("lean"); err != nil {
		t.Skip("Lean required")
	}
	t.Setenv("GOOS", "linux")
	args := []string{"-profile", "mutable", "-spec", kind, "-pkg", "slices", "-func", function}
	checkArgs := append(slices.Clone(args), "-proof", proof)
	var buf bytes.Buffer
	if err := run(append([]string{"check"}, checkArgs...), &buf); err == nil ||
		!strings.Contains(err.Error(), "supply -helper-proof") {
		t.Fatalf("expected a missing comparator proof error: %v", err)
	}
	for _, target := range []struct {
		arch string
		bits int
	}{{"386", 32}, {"amd64", 64}} {
		t.Run(target.arch, func(t *testing.T) {
			t.Setenv("GOARCH", target.arch)
			var program core.Program
			mutableJSON(t, "extract", args, &program)
			if !program.Writable || program.Bits != target.bits ||
				!slices.Equal(program.Inputs, []string{"[]uint64", "int", "int", "int"}) ||
				!slices.Equal(program.Results, results) ||
				len(program.Callees) != 1 || program.Callees[0].Package != "cmp" ||
				program.Callees[0].Function != "Less" || program.Callees[0].Bits != target.bits {
				t.Fatalf("unexpected partition program: %+v", program)
			}
			var packet struct {
				Status, Helper string
				Modules        map[string]string
				Hashes         map[string]string `json:"module_sha256"`
				Sites          []core.Obligation `json:"obligations"`
			}
			mutableJSON(t, "obligations", args, &packet)
			if packet.Status != "obligations_generated" || packet.Helper != "cmp.Less" ||
				!strings.Contains(packet.Modules["Audit"], "Callee0.Proof.proved") {
				t.Fatalf("incomplete partition obligations: status=%s helper=%s", packet.Status, packet.Helper)
			}
			for _, name := range append([]string{"Model", "Target", "Partition", "Contract", "Audit"}, support...) {
				if packet.Modules[name] == "" {
					t.Fatalf("missing obligations module %s", name)
				}
			}
			for name, source := range packet.Modules {
				if packet.Hashes[name] != digest([]byte(source)) {
					t.Fatalf("incorrect module hash for %s", name)
				}
			}
			siteKinds := make(map[string]int)
			for _, site := range packet.Sites {
				if site.Package != "slices" {
					continue
				}
				if site.Location.File != "zsortordered.go" || site.Location.Line == 0 {
					t.Fatalf("missing partition source location: %+v", site)
				}
				siteKinds[site.Kind]++
			}
			for _, kind := range []string{"invariant", "progress", "bounds", "write_bounds", "frame", "call_precondition"} {
				if siteKinds[kind] == 0 {
					t.Fatalf("missing partition obligation %s: %v", kind, siteKinds)
				}
			}

			var validated report
			mutableJSON(t, "validate", args, &validated)
			if validated.Status != "translation_validated" || len(validated.Certificate) != 64 || validated.Helper != "cmp.Less" {
				t.Fatalf("missing partition agreement: %+v", validated)
			}
			got := replayCheck(t, "model_proved", append(slices.Clone(checkArgs), "-helper-proof", partitionHelperProof)...)
			if got.Certificate != validated.Certificate || len(got.HelperProof) != 64 || got.Helper != "cmp.Less" ||
				got.Translation != "mutable_ir_model_agreement" {
				t.Fatalf("missing partition certificate: %+v", got)
			}
		})
	}
}

func TestMutablePartitionEqualReturnMutation(t *testing.T) {
	if _, err := exec.LookPath("lean"); err != nil {
		t.Skip("Lean required")
	}
	proof, err := filepath.Abs(partitionEqualProof)
	if err != nil {
		t.Fatal(err)
	}
	helper, err := filepath.Abs(partitionHelperProof)
	if err != nil {
		t.Fatal(err)
	}
	t.Setenv("GOOS", "linux")
	t.Setenv("GOARCH", "amd64")

	t.Setenv("GOWORK", "off")
	t.Chdir(t.TempDir())
	write := func(name, body string) {
		t.Helper()
		if err := os.WriteFile(name, []byte(body), 0600); err != nil {
			t.Fatal(err)
		}
	}
	write("go.mod", testutil.GoMod("example.org/partition"))
	const source = `package partition
import "cmp"
func Split[E cmp.Ordered](data []E, a, b, pivot int) int {
	data[a], data[pivot] = data[pivot], data[a]
	i, j := a+1, b-1
	for {
		for i <= j && !cmp.Less(data[a], data[i]) {
			i++
		}
		for i <= j && cmp.Less(data[a], data[j]) {
			j--
		}
		if i > j {
			break
		}
		data[i], data[j] = data[j], data[i]
		i++
		j--
	}
	return i
}
`
	args := partitionEqualArgs(".", "Split")
	checkArgs := append(slices.Clone(args), "-proof", proof, "-helper-proof", helper)
	write("partition.go", source)
	original := replayCheck(t, "model_proved", checkArgs...)

	write("partition.go", strings.Replace(source, "return i", "return j", 1))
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
  have pivotMin : ∀ k, 0 ≤ k → k < 1 →
      M4.Partition.read [1] 0 ≤ M4.Partition.read [1] k := by
    intro k _ hk
    have h : k = 0 := by omega
    subst k
    exact Nat.le_refl _
  obtain ⟨split, result, observed, pos, _⟩ :=
    spec [1] 0 1 0 (by decide) (by decide) (by decide) (by decide) pivotMin
  have actual : implementation [1] 0 1 0 = some (0, [1]) := by decide
  change implementation [1] 0 1 0 = some ((split : Int), result) at observed
  rw [actual] at observed
  have h := congrArg Prod.fst (Option.some.inj observed)
  change (0 : Int) = (split : Int) at h
  omega
#print axioms checked
`)
	if _, out, err := check.Run(model.String()); err != nil {
		t.Fatalf("expected a concrete contract refutation: %v %.700s", err, out)
	}
}
