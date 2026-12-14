package main

import (
	"bytes"
	"fmt"
	"os"
	"os/exec"
	"path/filepath"
	"strings"
	"testing"

	"github.com/nickethier/vergo/internal/check"
	"github.com/nickethier/vergo/internal/testutil"
)

func transferFixtures(t *testing.T) string {
	t.Helper()
	if _, err := exec.LookPath("lean"); err != nil {
		t.Skip("Lean required")
	}
	dir, err := filepath.Abs("../../examples/move")
	if err != nil {
		t.Fatal(err)
	}
	t.Setenv("GOWORK", "off")
	t.Chdir("../../research/fixtures")
	return dir
}

func TestMoveCLI(t *testing.T) {
	proofs := transferFixtures(t)
	step := []string{"-profile", "move", "-func", "Move", "-proof", filepath.Join(proofs, "Move.lean")}
	seq := []string{"-profile", "sequence", "-func", "MoveTwice", "-proof", filepath.Join(proofs, "MoveTwice.lean")}
	replayCheck(t, "unknown", seq...) // A separately checked helper proof is required.
	seq = append(seq, "-helper-proof", filepath.Join(proofs, "Move.lean"))
	t.Setenv("GOOS", "linux")
	for _, arch := range []string{"386", "amd64"} {
		t.Run(arch, func(t *testing.T) {
			t.Setenv("GOARCH", arch)
			for _, args := range [][]string{step, seq} {
				r := replayCheck(t, "model_proved", args...)
				if len(r.Certificate) != 64 || len(r.IR) != 64 || r.Translation != "record_ir_model_agreement" {
					t.Fatal("missing transfer evidence", r)
				}
				if args[1] == "sequence" && (r.Helper != "Move" || len(r.HelperProof) != 64) {
					t.Fatal("missing helper evidence", r)
				}
			}
		})
	}
}

// Alter only the Go source. First require the original proof to fail. Then
// check the mutant's exact result, model agreement and contract refutation
// together so a tactic failure alone cannot be counted as a detected bug.
func TestMoveMutants(t *testing.T) {
	proofs := transferFixtures(t)
	for _, tc := range []struct{ name, body, input, actual, expected string }{
		{"rejectAll", "return p, false", "⟨3, 4⟩ 2", "(⟨3, 4⟩, false)", "(⟨1, 6⟩, true)"},
		{"overflow", "if p.A < n { return p, false }; return Pool{p.A - n, p.B + n}, true",
			"⟨1, 18446744073709551615⟩ 1", "(⟨0, 0⟩, true)", "(⟨1, 18446744073709551615⟩, false)"},
	} {
		t.Run(tc.name, func(t *testing.T) {
			t.Chdir(t.TempDir())
			source := "package mutant\ntype Pool struct { A, B uint64 }\nfunc Move(p Pool, n uint64) (Pool, bool) { " + tc.body + " }\n"
			for path, data := range map[string]string{"go.mod": testutil.GoMod("mutant"), "move.go": source} {
				if err := os.WriteFile(path, []byte(data), 0600); err != nil {
					t.Fatal(err)
				}
			}
			args := []string{"-profile", "move", "-func", "Move"}
			bad := replayCheck(t, "unknown", append(args, "-proof", filepath.Join(proofs, "Move.lean"))...)
			if !strings.Contains(bad.Diagnostics, "Proof.lean") {
				t.Fatalf("expected algorithm proof failure: %.500s", bad.Diagnostics)
			}
			var src bytes.Buffer
			if err := run(append([]string{"emit"}, args...), &src); err != nil {
				t.Fatal(err)
			}
			fmt.Fprintf(&src, `
theorem checked : Agreement ∧ implementation %[1]s = %[2]s ∧ ¬ Contract.Contract := by
  refine ⟨validated, by decide, ?_⟩
  intro spec
  have mismatch : implementation %[1]s ≠ %[3]s := by decide
  exact mismatch (spec %[1]s (by decide) (by decide) (by decide)).1
#print axioms checked
`, tc.input, tc.actual, tc.expected)
			if _, out, err := check.Run(src.String()); err != nil {
				t.Fatalf("%v: %.700s", err, out)
			}
		})
	}
}

// Conservation and the ending pool cannot distinguish swapped flags.
func TestMoveSequenceMutation(t *testing.T) {
	proofs := transferFixtures(t)
	dir := t.TempDir()
	for _, file := range []string{"go.mod", "cases.go", "sequence.go"} {
		src, err := os.ReadFile(file)
		if err != nil {
			t.Fatal(err)
		}
		if file == "sequence.go" {
			src = bytes.Replace(src, []byte("return r, first, second"), []byte("return r, second, first"), 1)
		}
		if err := os.WriteFile(filepath.Join(dir, file), src, 0600); err != nil {
			t.Fatal(err)
		}
	}
	t.Chdir(dir)
	args := []string{"-profile", "sequence", "-func", "MoveTwice"}
	bad := replayCheck(t, "unknown", append(args, "-proof", filepath.Join(proofs, "MoveTwice.lean"), "-helper-proof", filepath.Join(proofs, "Move.lean"))...)
	if !strings.Contains(bad.Diagnostics, "Proof.lean") || strings.Contains(bad.Diagnostics, "HelperProof.lean") {
		t.Fatalf("expected a caller proof failure: %.500s", bad.Diagnostics)
	}
	var src bytes.Buffer
	if err := run(append([]string{"emit"}, args...), &src); err != nil {
		t.Fatal(err)
	}
	src.WriteString(`
theorem checked : Agreement ∧ Callee0.Agreement ∧
    implementation ⟨3, 4⟩ 5 2 = (⟨1, 6⟩, true, false) ∧ ¬ Contract.Contract := by
  refine ⟨validated, Callee0.validated, by decide, ?_⟩
  intro spec
  have bad : implementation ⟨3, 4⟩ 5 2 ≠ (⟨1, 6⟩, false, true) := by decide
  exact bad (spec.1 ⟨3, 4⟩ 5 2 (by decide) (by decide) (by decide) (by decide)).1
#print axioms checked
`)
	if _, out, err := check.Run(src.String()); err != nil {
		t.Fatalf("%v: %.700s", err, out)
	}
}
