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
	"github.com/nickethier/vergo/internal/core"
	"github.com/nickethier/vergo/internal/testutil"
)

func TestMutableArguments(t *testing.T) {
	for _, action := range []string{"extract", "emit", "obligations", "validate", "check"} {
		base := []string{action, "-profile", "mutable", "-func", "Reverse"}
		if action == "check" {
			base = append(base, "-proof", "Reverse.proof")
		}
		var a request
		if err := a.parse(base); err == nil {
			t.Fatalf("%s accepted a missing specification", action)
		}
		if err := a.parse(append(base, "-spec", "equal")); err == nil {
			t.Fatalf("%s accepted the equal specification", action)
		}
		for _, spec := range []string{"reverse", "reverse-range"} {
			if err := a.parse(append(base, "-spec", spec)); err != nil {
				t.Fatalf("%s rejected the %s specification: %v", action, spec, err)
			}
			if err := a.parse(append(base, "-spec", spec, "-helper-proof", "Helper.proof")); err == nil {
				t.Fatalf("%s accepted an unused helper proof for %s", action, spec)
			}
		}
	}
}

func TestMutableReverseCLI(t *testing.T) {
	if _, err := exec.LookPath("lean"); err != nil {
		t.Skip("Lean required")
	}
	proof := "../../examples/slices/Reverse.proof"
	args := []string{"-profile", "mutable", "-spec", "reverse", "-pkg", "slices", "-func", "Reverse"}
	t.Setenv("GOOS", "linux")
	for _, target := range []struct {
		arch string
		bits int
	}{{"386", 32}, {"amd64", 64}} {
		t.Run(target.arch, func(t *testing.T) {
			t.Setenv("GOARCH", target.arch)
			var p core.Program
			mutableJSON(t, "extract", args, &p)
			if !p.Writable || p.Bits != target.bits {
				t.Fatalf("expected writable int%d IR, got writable=%t int%d", target.bits, p.Writable, p.Bits)
			}
			var packet struct {
				Status  string
				Modules map[string]string
				Sites   []core.Obligation `json:"obligations"`
			}
			mutableJSON(t, "obligations", args, &packet)
			kinds := make(map[string]int)
			for _, site := range packet.Sites {
				kinds[site.Kind]++
			}
			if packet.Status != "obligations_generated" || kinds["write_bounds"] != 2 || kinds["frame"] == 0 ||
				!strings.Contains(packet.Modules["Contract"], "onView") ||
				!strings.Contains(packet.Modules["Audit"], "Proof.proved") {
				t.Fatalf("incomplete reversal obligations: %+v", packet.Sites)
			}
			got := replayCheck(t, "model_proved", append(args, "-proof", proof)...)
			if len(got.Certificate) != 64 || got.Translation != "mutable_ir_model_agreement" {
				t.Fatalf("missing mutable certificate: %+v", got)
			}
		})
	}
}

func TestMutableReverseRangeCLI(t *testing.T) {
	if _, err := exec.LookPath("lean"); err != nil {
		t.Skip("Lean required")
	}
	proof := "../../examples/slices/ReverseRange.proof"
	args := []string{"-profile", "mutable", "-spec", "reverse-range", "-pkg", "slices", "-func", "reverseRangeOrdered"}
	t.Setenv("GOOS", "linux")
	for _, target := range []struct {
		arch string
		bits int
	}{{"386", 32}, {"amd64", 64}} {
		t.Run(target.arch, func(t *testing.T) {
			t.Setenv("GOARCH", target.arch)
			var p core.Program
			mutableJSON(t, "extract", args, &p)
			if !p.Writable || p.Bits != target.bits || p.Package != "slices" || p.Function != "reverseRangeOrdered" {
				t.Fatalf("expected writable slices.reverseRangeOrdered int%d IR, got %+v", target.bits, p)
			}
			got := replayCheck(t, "model_proved", append(args, "-proof", proof)...)
			if len(got.Certificate) != 64 || got.Translation != "mutable_ir_model_agreement" {
				t.Fatalf("missing mutable certificate: %+v", got)
			}
		})
	}
}

func TestMutableReverseRangeExteriorMutation(t *testing.T) {
	if _, err := exec.LookPath("lean"); err != nil {
		t.Skip("Lean required")
	}
	proof, err := filepath.Abs("../../examples/slices/ReverseRange.proof")
	if err != nil {
		t.Fatal(err)
	}
	t.Setenv("GOWORK", "off")
	t.Setenv("GOOS", "linux")
	t.Setenv("GOARCH", "amd64")
	t.Chdir(t.TempDir())

	const originalSource = `package mutant

import "cmp"

func reverseRangeOrdered[E cmp.Ordered](data []E, a, b int) {
	i := a
	j := b - 1
	for i < j {
		data[i], data[j] = data[j], data[i]
		i++
		j--
	}
}
`
	if err := os.WriteFile("go.mod", []byte(testutil.GoMod("example.org/reverserange")), 0600); err != nil {
		t.Fatal(err)
	}
	if err := os.WriteFile("range.go", []byte(originalSource), 0600); err != nil {
		t.Fatal(err)
	}
	args := []string{"-profile", "mutable", "-spec", "reverse-range", "-func", "reverseRangeOrdered"}
	checked := replayCheck(t, "model_proved", append(args, "-proof", proof)...)

	mutant := strings.Replace(originalSource, "i := a", "i := 0", 1)
	if err := os.WriteFile("range.go", []byte(mutant), 0600); err != nil {
		t.Fatal(err)
	}
	var validated report
	mutableJSON(t, "validate", args, &validated)
	if validated.Status != "translation_validated" || validated.IR == checked.IR ||
		len(validated.Certificate) != 64 || validated.Certificate == checked.Certificate {
		t.Fatalf("expected a distinct validated mutant: %+v", validated)
	}
	bad := replayCheck(t, "unknown", append(args, "-proof", proof)...)
	if !strings.Contains(bad.Diagnostics, "Proof.lean") {
		t.Fatalf("expected an algorithm proof failure: %.500s", bad.Diagnostics)
	}

	var source bytes.Buffer
	if err := run(append([]string{"emit"}, args...), &source); err != nil {
		t.Fatal(err)
	}
	// The interval is reversed correctly for this input, but the prefix changes.
	source.WriteString(`
theorem checked : Agreement ∧ implementation [9, 8, 7, 9, 8, 6] 3 5 = some [8, 9, 7, 8, 9, 6] ∧
    ¬ Contract.Contract := by
  have output : implementation [9, 8, 7, 9, 8, 6] 3 5 = some [8, 9, 7, 8, 9, 6] := by decide
  refine ⟨validated, output, ?_⟩
  intro spec
  obtain ⟨result, observed, _, kept, _⟩ := spec [9, 8, 7, 9, 8, 6] 3 5 (by decide)
    (by decide) (by decide)
  change implementation [9, 8, 7, 9, 8, 6] 3 5 = some result at observed
  rw [output] at observed
  cases observed
  have differs : ([8, 9, 7, 8, 9, 6] : List Nat).take 3 ≠ [9, 8, 7, 9, 8, 6].take 3 := by decide
  exact differs kept
#print axioms checked
`)
	if _, out, err := check.Run(source.String()); err != nil {
		t.Fatalf("%v: %.700s", err, out)
	}
}

func TestMutableReverseRenamedAndMutated(t *testing.T) {
	if _, err := exec.LookPath("lean"); err != nil {
		t.Skip("Lean required")
	}
	proof, err := filepath.Abs("../../examples/slices/Reverse.proof")
	if err != nil {
		t.Fatal(err)
	}
	t.Setenv("GOWORK", "off")
	t.Setenv("GOOS", "linux")
	t.Setenv("GOARCH", "amd64")
	t.Chdir(t.TempDir())

	writeFile := func(name, body string) {
		t.Helper()
		if err := os.WriteFile(name, []byte(body), 0600); err != nil {
			t.Fatal(err)
		}
	}
	writeFile("go.mod", testutil.GoMod("example.org/mutable"))
	const renamed = `package mutable
func Exchange(items []uint64) {
	for left, right := 0, len(items)-1; left < right; left, right = left+1, right-1 {
		items[left], items[right] = items[right], items[left]
	}
}
`
	writeFile("change.go", renamed)
	args := []string{"-profile", "mutable", "-spec", "reverse", "-func", "Exchange"}
	original := replayCheck(t, "model_proved", append(args, "-proof", proof)...)

	writeFile("change.go", strings.Replace(renamed, "items[left], items[right] = items[right], items[left]",
		"items[left] = items[right]\n\t\titems[right] = items[left]", 1))
	var validated report
	mutableJSON(t, "validate", args, &validated)
	if validated.Status != "translation_validated" || validated.IR == original.IR ||
		len(validated.Certificate) != 64 || validated.Certificate == original.Certificate {
		t.Fatalf("expected a distinct validated mutant: %+v", validated)
	}
	bad := replayCheck(t, "unknown", append(args, "-proof", proof)...)
	if !strings.Contains(bad.Diagnostics, "Proof.lean") {
		t.Fatalf("expected an algorithm proof failure: %.500s", bad.Diagnostics)
	}

	var source bytes.Buffer
	if err := run(append([]string{"emit"}, args...), &source); err != nil {
		t.Fatal(err)
	}
	source.WriteString(`
theorem checked : Agreement ∧ implementation [1, 2] = some [2, 2] :=
  ⟨validated, by decide⟩
#print axioms checked
`)
	if _, out, err := check.Run(source.String()); err != nil {
		t.Fatalf("%v: %.700s", err, out)
	}
}

func mutableJSON(t *testing.T, action string, args []string, dst any) {
	t.Helper()
	var buf bytes.Buffer
	if err := run(append([]string{action}, args...), &buf); err != nil {
		t.Fatalf("%s: %v %s", action, err, buf.String())
	}
	if err := json.Unmarshal(buf.Bytes(), dst); err != nil {
		t.Fatalf("%s: %v %s", action, err, buf.String())
	}
}
