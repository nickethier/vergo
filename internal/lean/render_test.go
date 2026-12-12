package lean

import (
	"os"
	"os/exec"
	"path/filepath"
	"testing"

	"github.com/nickethier/vergo/internal/ir"
)

func model(t *testing.T, p ir.Program) string {
	t.Helper()
	p.Version = ir.Version
	if err := ir.Validate(&p); err != nil {
		t.Fatal(err)
	}
	got, err := Render(&p)
	if err != nil {
		t.Fatal(err)
	}
	for range 10 {
		again, err := Render(&p)
		if err != nil || again != got {
			t.Fatalf("unstable rendering: %v", err)
		}
	}
	return got
}

func prove(t *testing.T, src string) {
	t.Helper()
	path, err := exec.LookPath("lean")
	if err != nil {
		t.Skip("Lean 4.22 unavailable")
	}
	dir := t.TempDir()
	if err := os.WriteFile(filepath.Join(dir, "Test.lean"), []byte(src), 0600); err != nil {
		t.Fatal(err)
	}
	cmd := exec.Command(path, "-DwarningAsError=true", "Test.lean")
	cmd.Dir = dir
	cmd.Env = append(os.Environ(), "ELAN_TOOLCHAIN=leanprover/lean4:v4.22.0")
	if out, err := cmd.CombinedOutput(); err != nil {
		t.Fatalf("%v\n%s\n%s", err, out, src)
	}
}

func TestCapturedValuesAndBlockArguments(t *testing.T) {
	// A join receives a phi value, plus two live-ins from the entry block.
	// The intermediate block must also forward them transitively.
	src := model(t, ir.Program{Inputs: []string{"uint64", "uint64", "bool"}, Result: "uint64", Blocks: []ir.Block{
		{Ops: []ir.Op{
			{ID: 12, Type: "uint64", Kind: "-", Args: []int{0, 1}},
			{ID: 4, Type: "uint64", Kind: "+", Args: []int{0, 1}},
			{ID: 5, Type: "bool", Kind: "!", Args: []int{2}},
		}, Term: ir.Term{Kind: "if", Value: 5, Edges: []ir.Edge{{Target: 1, Args: []int{0}}, {Target: 2}}}},
		{Params: []ir.Param{{ID: 8, Type: "uint64"}}, Ops: []ir.Op{
			{ID: 9, Type: "uint64", Kind: "*", Args: []int{4, 8}},
			{ID: 10, Type: "uint64", Kind: "-", Args: []int{12, 9}},
		}, Term: ir.Term{Kind: "return", Value: 10}},
		{Term: ir.Term{Kind: "jump", Edges: []ir.Edge{{Target: 1, Args: []int{1}}}}},
	}})
	prove(t, src+`
example : implementation 3 1 0 = .number 18446744073709551606 := by decide
example : implementation 3 1 1 = .number 18446744073709551614 := by decide
example : implementation 18446744073709551615 1 0 = .number 18446744073709551614 := by decide
`)
}

func TestDivisionPanicEvenWhenResultIsUnused(t *testing.T) {
	src := model(t, ir.Program{Inputs: []string{"bool", "uint64", "uint64"}, Result: "bool", Blocks: []ir.Block{
		{Term: ir.Term{Kind: "if", Value: 0, Edges: []ir.Edge{{Target: 1}, {Target: 2}}}},
		{Ops: []ir.Op{
			{ID: 3, Type: "uint64", Kind: "/", Args: []int{1, 2}},
			{ID: 4, Type: "uint64", Kind: "%", Args: []int{2, 1}},
		}, Term: ir.Term{Kind: "return", Value: 0}},
		{Term: ir.Term{Kind: "return", Value: 0}},
	}})
	prove(t, src+`
example : implementation 0 0 0 = .flag false := by decide
example : implementation 1 2 0 = .divideByZero := by decide
example : implementation 1 0 2 = .divideByZero := by decide
example : implementation 1 2 2 = .flag true := by decide
`)
}

func TestNoArguments(t *testing.T) {
	src := model(t, ir.Program{Result: "bool", Blocks: []ir.Block{{
		Ops:  []ir.Op{{ID: 0, Type: "bool", Kind: "const", Value: "false"}},
		Term: ir.Term{Kind: "return", Value: 0},
	}}})
	prove(t, src+"example : implementation = .flag false := by decide\n")
}

func TestGuardedQuotient(t *testing.T) {
	src := model(t, ir.Program{Inputs: []string{"uint64", "uint64"}, Result: "uint64", Blocks: []ir.Block{
		{Ops: []ir.Op{
			{ID: 2, Type: "uint64", Kind: "const", Value: "0"},
			{ID: 3, Type: "bool", Kind: "!=", Args: []int{1, 2}},
		}, Term: ir.Term{Kind: "if", Value: 3, Edges: []ir.Edge{{Target: 1}, {Target: 2}}}},
		{Ops: []ir.Op{{ID: 4, Type: "uint64", Kind: "/", Args: []int{0, 1}}},
			Term: ir.Term{Kind: "return", Value: 4}},
		{Term: ir.Term{Kind: "return", Value: 2}},
	}})
	prove(t, src+`
theorem guarded (x y : Nat) : implementation x y = .number (if y = 0 then 0 else x / y) := by
  by_cases h : y = 0 <;> simp [implementation, h]
`)
}
