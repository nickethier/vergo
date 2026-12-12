package transition_test

import (
	"os/exec"
	"strings"
	"testing"

	"github.com/nickethier/vergo/internal/check"
	"github.com/nickethier/vergo/internal/transition"
)

func checkAgreement(t *testing.T, p *transition.Program, mutations map[string][2]string) {
	t.Helper()
	if _, e := exec.LookPath("lean"); e != nil {
		t.Skip("Lean required")
	}
	model, e := transition.Render(p)
	if e != nil {
		t.Fatal(e)
	}
	cert, e := transition.Certificate(p)
	if e != nil {
		t.Fatal(e)
	}
	cert += "\ntheorem checked : StepAgreement := step_validated\n#print axioms checked\n"
	if _, out, e := check.Run(model + cert); e != nil {
		t.Fatalf("%v\n%s\n%s", e, out, model+cert)
	}
	// Keep the quoted program and the proof unchanged. Alter only the model
	// under test. Each mutant must compile before it fails the equivalence proof.
	for name, m := range mutations {
		t.Run(name, func(t *testing.T) {
			mutant := strings.Replace(model, m[0], m[1], 1)
			if mutant == model {
				t.Fatalf("missing mutation site: %q in %s", m[0], model)
			}
			if _, out, e := check.Run(mutant + "\ntheorem checked : True := by trivial\n#print axioms checked\n"); e != nil {
				t.Fatalf("invalid mutant: %v %s", e, out)
			}
			if _, out, e := check.Run(mutant + cert); e == nil || !strings.Contains(out, "error:") {
				t.Fatalf("expected proof rejection: %v %s", e, out)
			}
		})
	}
}

func TestCertificateSum8(t *testing.T) {
	p, e := transition.Load(".", "../../examples/sum", "Sum8")
	if e != nil {
		t.Fatal(e)
	}
	checkAgreement(t, p, map[string][2]string{
		"reverse": {" < ", " > "},
		"swap":    {".next ((s0 + s1) % 256) ((s1 + 1) % 256)", ".next ((s1 + 1) % 256) ((s0 + s1) % 256)"},
		"initial": {"run x0 256 0 0", "run x0 256 1 0"},
	})
}

func TestCertificateNoInputs(t *testing.T) {
	c := &transition.Expr{Kind: "const", Type: "uint8", Value: "1"}
	v := &transition.Expr{Kind: "slot", Type: "uint8"}
	p := &transition.Program{Version: 1, Bits: 64, Result: "uint8", Slots: []transition.Slot{{Type: "uint8", Init: c}},
		Step: &transition.Node{Kind: "return", Values: []*transition.Expr{v}}}
	checkAgreement(t, p, nil)
}

func TestCertificateNested(t *testing.T) {
	arg := func(i int) *transition.Expr { return &transition.Expr{Kind: "arg", Index: i, Type: "uint8"} }
	slot := func(i int) *transition.Expr { return &transition.Expr{Kind: "slot", Index: i, Type: "uint8"} }
	one := &transition.Expr{Kind: "const", Type: "uint8", Value: "1"}
	dec := func(x *transition.Expr) *transition.Expr {
		return &transition.Expr{Kind: "-", Type: "uint8", X: x, Y: one}
	}
	p := &transition.Program{Version: 1, Bits: 64, Result: "uint8", Inputs: []string{"uint8", "uint8"}, Slots: []transition.Slot{{Type: "uint8", Init: arg(0)}, {Type: "uint8", Init: dec(arg(1))}, {Type: "uint8", Init: arg(1)}},
		Step: &transition.Node{Kind: "next", Values: []*transition.Expr{slot(1), slot(0), dec(slot(2))}}}
	for i, k := range []string{"!=", "==", "<", ">", ">=", "<="} {
		p.Step = &transition.Node{Kind: "branch", Cond: &transition.Expr{Kind: k, Type: "bool", X: slot(i % 3), Y: arg(i % 2)}, Yes: p.Step, No: &transition.Node{Kind: "return", Values: []*transition.Expr{slot(i % 3)}}}
	}
	checkAgreement(t, p, nil)
}
