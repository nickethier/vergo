package core_test

import (
	"fmt"
	"math"
	"os/exec"
	"strings"
	"testing"

	"github.com/nickethier/vergo/internal/check"
	"github.com/nickethier/vergo/internal/core"
)

func TestTransferModels(t *testing.T) {
	if _, err := exec.LookPath("lean"); err != nil {
		t.Skip("Lean required")
	}
	const max = math.MaxUint64
	// Include both orders of success and failure, exact capacity, and
	// cases where the second call would differ if it used the initial pool.
	inputs := [][4]uint64{
		{0, 0, 0, 0}, {3, 4, 2, 1}, {3, 4, 4, 3}, {3, 4, 2, 2},
		{1, max, 1, 0}, {max, 0, max, 1}, {max, max, max, max},
		{max, max - 3, 2, 2}, {max, max - 3, 4, 3}, {max, 0, 1 << 63, (1 << 63) - 1},
	}
	want := nativeTransfer(t, inputs)
	for _, tc := range []struct{ name, kind, from, to string }{
		{"Move", "move", "p.a < n", "p.b < n"},
		{"MoveTwice", "sequence", "Transfer.implementation (Transfer.implementation p n).1 m", "Transfer.implementation p m"},
	} {
		t.Run(tc.name, func(t *testing.T) {
			p := evalLoad(t, "../../research/fixtures", ".", tc.name)
			model, err := core.Render(p, tc.kind)
			if err != nil {
				t.Fatal(err)
			}
			var cases strings.Builder
			for i, in := range inputs {
				w := want[i]
				arg := fmt.Sprintf("⟨%d, %d⟩ %d", in[0], in[1], in[2])
				result := fmt.Sprintf("(⟨%d, %d⟩, %t)", w[0], w[1], w[2] == 1)
				if tc.kind == "sequence" {
					arg += fmt.Sprintf(" %d", in[3])
					result = fmt.Sprintf("(⟨%d, %d⟩, %t, %t)", w[3], w[4], w[2] == 1, w[5] == 1)
				}
				for _, fn := range []string{"implementation", "interpreted"} {
					fmt.Fprintf(&cases, "example : %s %s = %s := by decide\n", fn, arg, result)
				}
			}
			const audit = "\ntheorem checked : Agreement := validated\n#print axioms checked\n"
			if _, out, err := check.Run(model + "\n" + cases.String() + audit); err != nil {
				t.Fatalf("native replay: %v %.800s", err, out)
			}
			// Keep the original operand tree and make a well-typed edit to
			// the executable field projection or the second call's argument.
			cut := strings.LastIndex(model, "-- Agreement certificate")
			if cut < 0 || !strings.Contains(model[:cut], tc.from) {
				t.Fatal("missing mutation site")
			}
			mutant := strings.Replace(model[:cut], tc.from, tc.to, 1)
			if _, out, err := check.Run(mutant + "\ntheorem checked : True := trivial\n#print axioms checked\n"); err != nil {
				t.Fatalf("ill-typed edit: %v %.500s", err, out)
			}
			if _, out, err := check.Run(mutant + model[cut:] + audit); err == nil || !strings.Contains(out, "error: tactic 'rfl' failed") {
				t.Fatalf("expected failed agreement: %v %.500s", err, out)
			}
		})
	}
}
