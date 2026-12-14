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

const partialInsertionProof = "../../examples/slices/PartialInsertion.proof"
const partialInsertionFunction = "partialInsertionSortOrdered"

func partialInsertionArgs(pkg string) []string {
	return []string{"-profile", "mutable", "-spec", "partial-insertion", "-pkg", pkg, "-func", partialInsertionFunction}
}

func TestMutablePartialInsertionObligations(t *testing.T) {
	t.Setenv("GOOS", "linux")
	args := partialInsertionArgs("slices")
	for _, target := range []struct {
		arch string
		bits int
	}{{"386", 32}, {"amd64", 64}} {
		t.Run(target.arch, func(t *testing.T) {
			t.Setenv("GOARCH", target.arch)
			var program core.Program
			mutableJSON(t, "extract", args, &program)
			if !program.Writable || program.Bits != target.bits || program.Function != partialInsertionFunction ||
				!slices.Equal(program.Inputs, []string{"[]uint64", "int", "int"}) ||
				!slices.Equal(program.Results, []string{"bool", "[]uint64"}) ||
				len(program.Callees) != 1 || program.Callees[0].Package != "cmp" ||
				program.Callees[0].Function != "Less" || program.Callees[0].Bits != target.bits {
				t.Fatalf("unexpected partial insertion program: %+v", program)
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
			if packet.Status != "obligations_generated" || packet.Helper != "cmp.Less" ||
				len(packet.HelperIR) != 64 || len(packet.HelperContract) != 64 ||
				!strings.Contains(packet.Modules["Audit"], "Callee0.Proof.proved") {
				t.Fatalf("incomplete partial insertion obligations: status=%s helper=%s", packet.Status, packet.Helper)
			}
			for _, name := range []string{"Model", "Target", "InsertionStep", "PartialStep", "Contract", "Audit"} {
				if packet.Modules[name] == "" {
					t.Fatalf("missing obligations module %s", name)
				}
			}
			for name, source := range packet.Modules {
				if packet.Hashes[name] != digest([]byte(source)) {
					t.Fatalf("incorrect module hash for %s", name)
				}
			}
			kinds := make(map[string]int)
			progressPhases := make(map[string]bool)
			for _, site := range packet.Sites {
				if site.Package == "slices" {
					if site.Location.File != "zsortordered.go" || site.Location.Line == 0 {
						t.Fatalf("missing partial insertion source location: %+v", site)
					}
					kinds[site.Kind]++
					if site.Kind == "progress" {
						_, state, _ := strings.Cut(site.Goal, "for (")
						first, rest, _ := strings.Cut(state, ", ")
						second, _, _ := strings.Cut(rest, ", ")
						progressPhases[first+", "+second] = true
					}
				}
			}
			for _, phase := range []string{"false, false", "false, true", "true, false", "true, true"} {
				if !progressPhases[phase] {
					t.Fatalf("missing progress obligation for phase %s: %v", phase, progressPhases)
				}
			}
			for _, kind := range []string{"invariant", "bounds", "write_bounds", "frame", "call_precondition"} {
				if kinds[kind] == 0 {
					t.Fatalf("missing partial insertion obligation %s: %v", kind, kinds)
				}
			}
		})
	}
}

func TestMutablePartialInsertionCLI(t *testing.T) {
	if _, err := exec.LookPath("lean"); err != nil {
		t.Skip("Lean required")
	}
	t.Setenv("GOOS", "linux")
	args := partialInsertionArgs("slices")
	checkArgs := append(slices.Clone(args), "-proof", partialInsertionProof)
	for _, arch := range []string{"386", "amd64"} {
		t.Run(arch, func(t *testing.T) {
			t.Setenv("GOARCH", arch)
			var buf bytes.Buffer
			if err := run(append([]string{"check"}, checkArgs...), &buf); err == nil ||
				!strings.Contains(err.Error(), "supply -helper-proof") {
				t.Fatalf("expected a missing comparator proof error: %v", err)
			}
			var validated report
			mutableJSON(t, "validate", args, &validated)
			if validated.Status != "translation_validated" || len(validated.Certificate) != 64 ||
				validated.Helper != "cmp.Less" {
				t.Fatalf("missing partial insertion agreement: %+v", validated)
			}
			got := replayCheck(t, "model_proved", append(slices.Clone(checkArgs), "-helper-proof", insertionHelperProof)...)
			if got.IR != validated.IR || got.Certificate != validated.Certificate || len(got.HelperProof) != 64 || got.Helper != "cmp.Less" ||
				got.Translation != "mutable_ir_model_agreement" {
				t.Fatalf("missing partial insertion proof evidence: %+v", got)
			}
		})
	}
}

func TestMutablePartialInsertionShortFlagMutation(t *testing.T) {
	if _, err := exec.LookPath("lean"); err != nil {
		t.Skip("Lean required")
	}
	proof, err := filepath.Abs(partialInsertionProof)
	if err != nil {
		t.Fatal(err)
	}
	helper, err := filepath.Abs(insertionHelperProof)
	if err != nil {
		t.Fatal(err)
	}
	t.Setenv("GOOS", "linux")
	t.Setenv("GOARCH", "amd64")

	slicesDir, err := exec.Command("go", "list", "-f", "{{.Dir}}", "slices").Output()
	if err != nil {
		t.Fatal(err)
	}
	stdlib, err := os.ReadFile(filepath.Join(strings.TrimSpace(string(slicesDir)), "zsortordered.go"))
	if err != nil {
		t.Fatal(err)
	}
	const declaration = "\nfunc " + partialInsertionFunction
	const earlyReturn = "if b-a < shortestShifting {\n\t\t\treturn false"
	_, tail, found := strings.Cut(string(stdlib), declaration)
	body, _, ended := strings.Cut(tail, "\n}\n")
	if !found || !ended || strings.Count(body, earlyReturn) != 1 {
		t.Fatal("expected a partialInsertionSortOrdered body with the short-window false return")
	}
	source := "package partialinsertion\n\nimport \"cmp\"\n" + declaration + body + "\n}\n"

	t.Setenv("GOWORK", "off")
	t.Chdir(t.TempDir())
	write := func(name, body string) {
		t.Helper()
		if err := os.WriteFile(name, []byte(body), 0600); err != nil {
			t.Fatal(err)
		}
	}
	write("go.mod", testutil.GoMod("example.org/partialinsertion"))
	args := partialInsertionArgs(".")
	checkArgs := append(slices.Clone(args), "-proof", proof, "-helper-proof", helper)
	write("partial.go", source)
	var original report
	mutableJSON(t, "validate", args, &original)
	if original.Status != "translation_validated" || len(original.Certificate) != 64 {
		t.Fatalf("expected baseline translation agreement: %+v", original)
	}

	write("partial.go", strings.Replace(source, earlyReturn, strings.Replace(earlyReturn, "false", "true", 1), 1))
	var validated report
	mutableJSON(t, "validate", args, &validated)
	if validated.Status != "translation_validated" || validated.IR == original.IR ||
		len(validated.Certificate) != 64 || validated.Certificate == original.Certificate || validated.Helper != "cmp.Less" {
		t.Fatalf("expected a distinct validated mutant: %+v", validated)
	}
	t.Run("proof-rejected", func(t *testing.T) {
		bad := replayCheck(t, "unknown", checkArgs...)
		if !slices.ContainsFunc(check.Diagnostics(bad.Diagnostics), func(d check.Diagnostic) bool {
			return filepath.Base(d.File) == "Proof.lean" && d.Severity == "error"
		}) {
			t.Fatalf("expected a partial insertion proof failure: %.700s", bad.Diagnostics)
		}
	})
	t.Run("contract-refuted", func(t *testing.T) {
		var model bytes.Buffer
		if err := run(append([]string{"emit"}, args...), &model); err != nil {
			t.Fatal(err)
		}
		model.WriteString(partialInsertionRefutation)
		if _, out, err := check.Run(model.String()); err != nil {
			t.Fatalf("expected a concrete short-window refutation: %v %.700s", err, out)
		}
	})
}

const partialInsertionRefutation = `
theorem checked : Agreement ∧ ¬ Contract.Contract := by
  refine ⟨validated, ?_⟩
  intro spec
  have bounded : M4.PartialStep.Bounded [2, 1] 0 2 := by
    unfold M4.PartialStep.Bounded
    simp
  obtain ⟨flag, result, observed, _, sorted, _⟩ :=
    spec [2, 1] 0 2 (by decide) (by decide) (by decide) bounded
  have actual : implementation [2, 1] 0 2 = some (true, [2, 1]) := by decide
  change implementation [2, 1] 0 2 = some (flag, result) at observed
  rw [actual] at observed
  cases observed
  exact (by decide : ¬ ([2, 1] : List Nat).Pairwise (· ≤ ·)) (sorted rfl)
#print axioms checked
`
