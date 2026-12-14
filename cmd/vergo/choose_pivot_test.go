//go:build stdlib

package main

import (
	"bytes"
	"os"
	"os/exec"
	"path/filepath"
	"runtime"
	"slices"
	"strings"
	"testing"

	"github.com/nickethier/vergo/internal/check"
	"github.com/nickethier/vergo/internal/core"
	"github.com/nickethier/vergo/internal/testutil"
)

const choosePivotProof = "../../examples/slices/ChoosePivot.proof"

func choosePivotArgs(pkg string) []string {
	return []string{"-profile", "ordered", "-spec", "choose-pivot", "-pkg", pkg, "-func", "choosePivotOrdered"}
}

func TestChoosePivotCLI(t *testing.T) {
	if _, err := exec.LookPath("lean"); err != nil {
		t.Skip("Lean required")
	}
	t.Setenv("GOOS", "linux")
	for _, arch := range []string{"386", "amd64"} {
		t.Run(arch, func(t *testing.T) {
			t.Setenv("GOARCH", arch)
			args := choosePivotArgs("slices")
			var extracted struct {
				Program core.Program
				Callee  core.Program
			}
			mutableJSON(t, "extract", args, &extracted)
			if extracted.Callee.Package != "cmp" || extracted.Callee.Function != "Less" {
				t.Fatal("missing cmp.Less")
			}
			var packet struct {
				Status, Helper string
				Modules        map[string]string
				Sites          []core.Obligation `json:"obligations"`
			}
			mutableJSON(t, "obligations", args, &packet)
			if packet.Status != "obligations_generated" || packet.Helper != "cmp.Less" || !strings.Contains(packet.Modules["Audit"], ".Contract.Contract ∧") {
				t.Fatalf("missing helper contract in obligations: %s", packet.Modules["Audit"])
			}
			paths := agreementPaths(&extracted.Program)
			if len(paths) < 7 {
				t.Fatalf("missing transitive calls: %v", paths)
			}
			for _, ns := range paths {
				if !strings.Contains(packet.Modules["Audit"], ns+".Agreement") || !strings.Contains(packet.Modules["Audit"], ns+".validated") {
					t.Fatalf("audit omitted %s", ns)
				}
			}
			if !slices.ContainsFunc(packet.Sites, func(site core.Obligation) bool {
				return site.Function == "order2Ordered" && site.Kind == "bounds" && site.Location.File == "zsortordered.go"
			}) {
				t.Fatal("missing order2Ordered bounds obligation")
			}
			var validated report
			mutableJSON(t, "validate", args, &validated)
			got := replayCheck(t, "model_proved", append(args, "-proof", choosePivotProof, "-helper-proof", partitionHelperProof)...)
			if validated.Status != "translation_validated" || got.Certificate != validated.Certificate || got.Helper != "cmp.Less" ||
				!strings.Contains(got.Diagnostics, "[propext, Classical.choice, Quot.sound]") {
				t.Fatalf("missing choose-pivot certificate: %+v", got)
			}
		})
	}
}

func TestChoosePivotSourceMutation(t *testing.T) {
	if _, err := exec.LookPath("lean"); err != nil {
		t.Skip("Lean required")
	}
	proof, err := filepath.Abs(choosePivotProof)
	if err != nil {
		t.Fatal(err)
	}
	helper, err := filepath.Abs(partitionHelperProof)
	if err != nil {
		t.Fatal(err)
	}
	data, err := os.ReadFile(filepath.Join(runtime.GOROOT(), "src", "slices", "zsortordered.go"))
	if err != nil {
		t.Fatal(err)
	}
	_, body, ok := strings.Cut(string(data), "func choosePivotOrdered[")
	body, _, end := strings.Cut(body, "func reverseRangeOrdered[")
	if !ok || !end {
		t.Fatal("missing installed helper chain")
	}
	source := `package pivot
import "cmp"
type sortedHint int
const (unknownHint sortedHint = iota; increasingHint; decreasingHint)
` + "func choosePivotOrdered[" + body
	t.Setenv("GOWORK", "off")
	t.Chdir(t.TempDir())
	write := func(name, body string) {
		t.Helper()
		if err := os.WriteFile(name, []byte(body), 0600); err != nil {
			t.Fatal(err)
		}
	}
	write("go.mod", testutil.GoMod("example.org/pivot"))
	args := choosePivotArgs(".")
	proofArgs := append(slices.Clone(args), "-proof", proof, "-helper-proof", helper)

	write("pivot.go", source)
	replayCheck(t, "model_proved", proofArgs...)

	const old = "return j, increasingHint"
	if !strings.Contains(source, old) {
		t.Fatal("missing mutation site")
	}
	write("pivot.go", strings.Replace(source, old, "return b, increasingHint", 1))
	var validated report
	mutableJSON(t, "validate", args, &validated)
	if validated.Status != "translation_validated" {
		t.Fatalf("mutant failed Agreement: %+v", validated)
	}
	bad := replayCheck(t, "unknown", proofArgs...)
	if !slices.ContainsFunc(check.Diagnostics(bad.Diagnostics), func(d check.Diagnostic) bool {
		return filepath.Base(d.File) == "Proof.lean" && d.Severity == "error"
	}) {
		t.Fatalf("expected pivot proof failure: %.1000s", bad.Diagnostics)
	}
	var model bytes.Buffer
	if err := run(append([]string{"emit"}, args...), &model); err != nil {
		t.Fatal(err)
	}
	model.WriteString(`
theorem checked : ¬ Contract.Contract := by
  intro h
  obtain ⟨pivot, hint, heq, _, upper, _⟩ := h [0] 0 1 (by decide) (by decide) (by decide)
  have concrete : implementation [0] 0 1 = some (1, 1) := by decide
  change implementation [0] 0 1 = some (pivot, hint) at heq
  rw [concrete] at heq
  cases heq
  exact (by decide : ¬ (1 < (1 : Int))) upper
#print axioms checked
`)
	if _, out, err := check.Run(model.String()); err != nil {
		t.Fatalf("mutant lacks an out-of-range witness: %v\n%.1000s", err, out)
	}

	const read = "a-1, a, a+1"
	if !strings.Contains(source, read) {
		t.Fatal("missing median-adjacent mutation site")
	}
	write("pivot.go", strings.Replace(source, read, "a-50, a, a+1", 1))
	mutableJSON(t, "validate", args, &validated)
	if validated.Status != "translation_validated" {
		t.Fatalf("read mutant failed Agreement: %+v", validated)
	}
	bad = replayCheck(t, "unknown", proofArgs...)
	if !slices.ContainsFunc(check.Diagnostics(bad.Diagnostics), func(d check.Diagnostic) bool {
		return filepath.Base(d.File) == "Proof.lean" && d.Severity == "error"
	}) {
		t.Fatalf("expected guard proof failure: %.1000s", bad.Diagnostics)
	}
	model.Reset()
	if err := run(append([]string{"emit"}, args...), &model); err != nil {
		t.Fatal(err)
	}
	model.WriteString(`
theorem checked : ¬ Contract.Contract := by
  intro h
  obtain ⟨pivot, hint, heq, _⟩ := h (List.replicate 50 0) 0 50 (by decide) (by decide) (by decide)
  have guardFailed : implementation (List.replicate 50 0) 0 50 = none := by decide
  change implementation (List.replicate 50 0) 0 50 = some (pivot, hint) at heq
  rw [guardFailed] at heq
  contradiction
#print axioms checked
`)
	if _, out, err := check.Run(model.String()); err != nil {
		t.Fatalf("mutant lacks a failed-guard witness: %v\n%.1000s", err, out)
	}

	const site = "if l >= 8 {"
	if !strings.Contains(source, site) {
		t.Fatal("missing escape insertion site")
	}
	write("pivot.go", strings.Replace(source, site, "escaped = &swaps\n"+site, 1)+"\nvar escaped *int\n")
	if _, err := core.Load(".", ".", "choosePivotOrdered"); err == nil || !strings.Contains(err.Error(), "unsupported local storage or address use") {
		t.Fatalf("expected SSA rejection of escaping &swaps: %v", err)
	}
}
