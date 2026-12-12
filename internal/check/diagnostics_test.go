package check

import (
	"os/exec"
	"slices"
	"strings"
	"testing"
)

func TestDiagnosticsFromLean(t *testing.T) {
	if _, err := exec.LookPath("lean"); err != nil {
		t.Skip("Lean 4.22.0 required")
	}
	const proof = `import Std
theorem pair (n : Nat) (h : 0 < n) : n = 5 ∧ n = 6 := by
  constructor

theorem bad (a : Nat) : a = 3 := by
  rfl

theorem broken (p : Bool) : p = true := by
  exact True.intro
`
	_, out, err := RunModules([]Module{{"Vergo.Proof", proof}, {"Audit", ""}})
	ds := Diagnostics(out)
	if err == nil || len(ds) != 3 {
		t.Fatalf("expected three diagnostics: %v %s", err, out)
	}
	p := ds[0]
	if p.Module != "Vergo.Proof" || p.File != "Vergo/Proof.lean" || p.Line != 2 || p.Column != 54 ||
		p.Severity != "error" || !strings.HasPrefix(p.Message, "unsolved goals\n") || len(p.Goals) != 2 {
		t.Fatalf("unexpected header or goal count: %+v", p)
	}
	for i, c := range []string{"left", "right"} {
		g := p.Goals[i]
		if g.Case != c || !slices.Equal(g.Hypotheses, []string{"n : Nat", "h : 0 < n"}) || g.Goal != []string{"n = 5", "n = 6"}[i] {
			t.Fatalf("unexpected case: %+v", g)
		}
	}
	bad := ds[1]
	if bad.Line != 6 || bad.Column != 2 || len(bad.Goals) != 1 || bad.Goals[0].Goal != "a = 3" ||
		!slices.Equal(bad.Goals[0].Hypotheses, []string{"a : Nat"}) {
		t.Fatalf("unexpected tactic context: %+v", bad)
	}
	if len(ds[2].Goals) != 0 || !strings.Contains(ds[2].Message, "expected to have type\n  p = true : Prop") {
		t.Fatalf("lost type mismatch: %+v", ds[2])
	}
}

func TestDiagnosticContexts(t *testing.T) {
	const output = `earlier output
Proof.lean:2:11: error: unsolved goals
case zero
⊢ 0 = 0

case succ
n✝ : Nat
h :
  n✝ = 0 ∧
    n✝ < 2
t : Nat := n✝ + 2
⊢ n✝ + 1 = 0 ∧
    t = 2
Proof.lean:3:0: warning: example
`
	ds := Diagnostics(strings.ReplaceAll(output, "\n", "\r\n"))
	if len(ds) != 2 || len(ds[0].Goals) != 2 || ds[1].Severity != "warning" || ds[1].Message != "example" {
		t.Fatalf("unexpected diagnostics: %+v", ds)
	}
	a, b := ds[0].Goals[0], ds[0].Goals[1]
	if len(a.Hypotheses) != 0 || a.Goal != "0 = 0" || b.Case != "succ" ||
		!slices.Equal(b.Hypotheses, []string{"n✝ : Nat", "h :\n  n✝ = 0 ∧\n    n✝ < 2", "t : Nat := n✝ + 2"}) ||
		b.Goal != "n✝ + 1 = 0 ∧\n    t = 2" {
		t.Fatalf("incorrect goal context: %+v", ds)
	}
	for _, s := range []string{"", "'checked' depends on axioms: [propext]", "⊢ False", "Proof.lean:99999999999999999999999999:0: error: x"} {
		if got := Diagnostics(s); len(got) != 0 {
			t.Fatalf("unexpected diagnostic: %+v", got)
		}
	}
}
