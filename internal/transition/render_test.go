package transition_test

import (
	"os"
	"os/exec"
	"testing"

	"github.com/nickethier/vergo/internal/check"
	"github.com/nickethier/vergo/internal/transition"
)

func checkByteLean(t *testing.T, src string) {
	t.Helper()
	if _, err := exec.LookPath("lean"); err != nil {
		t.Skip("Lean required")
	}
	if _, out, err := check.Run(src + "\n#print axioms checked\n"); err != nil {
		t.Fatalf("%v\n%s\n%s", err, out, src)
	}
}

func TestRenderSum8(t *testing.T) {
	p, err := transition.Load(".", "../../examples/sum", "Sum8")
	if err != nil {
		t.Fatal(err)
	}
	src, err := transition.Render(p)
	if err != nil {
		t.Fatal(err)
	}
	if again, e := transition.Render(p); e != nil || again != src {
		t.Fatalf("non-deterministic model %v", e)
	}
	proof, err := os.ReadFile("../../examples/sum/Sum8.proof")
	if err != nil {
		t.Fatal(err)
	}
	body, err := check.Tactics(string(proof))
	if err != nil {
		t.Fatal(err)
	}
	checkByteLean(t, src+`
def prefixSum : Nat → Nat
  | 0 => 0
  | i+1 => prefixSum i + i

theorem checked : ∀ x0 : Nat, x0 < 256 →
    (∃ out, implementation x0 = some out ∧ out = prefixSum x0 % 256) := by
  `+body)
}

func TestRenderByteState(t *testing.T) {
	// A three-slot transition swaps two fields in parallel, while the third
	// field counts backward. Both input-dependent initializers wrap.
	arg := func(i int) *transition.Expr { return &transition.Expr{Kind: "arg", Type: "uint8", Index: i} }
	slot := func(i int) *transition.Expr { return &transition.Expr{Kind: "slot", Type: "uint8", Index: i} }
	binary := func(op string, a, b *transition.Expr) *transition.Expr {
		return &transition.Expr{Kind: op, Type: "uint8", X: a, Y: b}
	}
	one := &transition.Expr{Kind: "const", Type: "uint8", Value: "1"}
	zero := &transition.Expr{Kind: "const", Type: "uint8", Value: "0"}
	p := &transition.Program{Version: 1, Bits: 64, Inputs: []string{"uint8", "uint8"}, Result: "uint8",
		Slots: []transition.Slot{
			{Type: "uint8", Init: binary("-", arg(0), one)},
			{Type: "uint8", Init: binary("+", arg(1), one)},
			{Type: "uint8", Init: arg(1)},
		},
		Step: &transition.Node{Kind: "branch", Cond: &transition.Expr{Kind: "!=", Type: "bool", X: slot(2), Y: zero},
			Yes: &transition.Node{Kind: "next", Values: []*transition.Expr{slot(1), slot(0), binary("-", slot(2), one)}},
			No:  &transition.Node{Kind: "return", Values: []*transition.Expr{slot(0)}},
		}}
	model, err := transition.Render(p)
	if err != nil {
		t.Fatal(err)
	}
	p.Step.Yes.Values[0] = slot(99)
	if _, err := transition.Render(p); err == nil {
		t.Fatal("accepted missing slot")
	}
	checkByteLean(t, model+`
theorem checked :
    implementation 0 0 = some 255 ∧ implementation 0 1 = some 2 ∧
    implementation 0 2 = some 255 ∧ step 0 255 255 0 255 = .next 0 255 254 := by
  decide
`)
}
