package core_test

import (
	"os/exec"
	"testing"

	"github.com/nickethier/vergo/internal/check"
	"github.com/nickethier/vergo/internal/core"
)

// Ordinary signed loop arithmetic wraps at the target width. Check both
// endpoints and both overflow directions independently of model agreement.
func TestSignedDifferenceBounds(t *testing.T) {
	if _, err := exec.LookPath("lean"); err != nil {
		t.Skip("Lean required")
	}
	xs := &core.Expr{Op: "arg", Type: "[]uint64"}
	a := &core.Expr{Op: "arg", Type: "int", ID: 1}
	b := &core.Expr{Op: "arg", Type: "int", ID: 2}
	delta := &core.Expr{Op: "-", Type: "int", Args: []*core.Expr{a, b}}
	p := &core.Program{
		Version: 1, Writable: true,
		Inputs: []string{"[]uint64", "int", "int"}, Slots: []string{"int", "[]uint64"}, Results: []string{"int", "[]uint64"},
		Entry: &core.Node{Kind: "next", Checks: []*core.Expr{delta}, Values: []*core.Expr{delta, xs}},
		Step:  &core.Node{Kind: "return", Values: []*core.Expr{{Op: "slot", Type: "int"}, {Op: "slot", Type: "[]uint64", ID: 1}}},
	}
	for _, bits := range []int{32, 64} {
		p.Bits = bits
		model, err := core.Render(p, "auto")
		if err != nil {
			t.Fatal(err)
		}
		const probe = `
example : implementation [] 0 (indexLimit - 1) = some (1 - indexLimit, []) := by decide
example : implementation [] (-1) (indexLimit - 1) = some (-indexLimit, []) := by decide
example : implementation [] (-indexLimit) 1 = some (indexLimit - 1, []) := by decide
example : implementation [] (indexLimit - 2) (-1) = some (indexLimit - 1, []) := by decide
example : implementation [] (indexLimit - 1) (-1) = some (-indexLimit, []) := by decide
theorem checked : Agreement := validated
#print axioms checked
`
		if _, out, err := check.Run(model + probe); err != nil {
			t.Fatalf("int%d: %v\n%.1200s", bits, err, out)
		}
	}
}
