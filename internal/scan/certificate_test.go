package scan_test

import (
	"os/exec"
	"strings"
	"testing"

	"github.com/nickethier/vergo/internal/check"
	"github.com/nickethier/vergo/internal/scan"
)

// Keep the quoted scan fixed while changing only the executable translation.
// A syntax error in a mutant would not be evidence of a failed agreement.
func TestScanCertificate(t *testing.T) {
	if _, err := exec.LookPath("lean"); err != nil {
		t.Skip("Lean required")
	}
	for _, tc := range []struct{ fn, from, to string }{
		{"Equal", "ys[i]?", "xs[i]?"},
		{"Index", "xs.length+1", "xs.length"},
		{"Index", "then (if i < xs.length", "then (if i ≤ xs.length"},
		{"Index", "(i + 1) < indexLimit", "(i + 1) ≤ indexLimit"},
		{"Index", "(.done (-1))", "(.done 0)"},
		{"Max", "(max acc", "(min acc"},
		{"Min", "then .panic", "then .invalid"},
		{"Contains", "v ≥ 0", "v > 0"},
	} {
		t.Run(tc.fn, func(t *testing.T) {
			p, err := scan.Load(".", "slices", tc.fn)
			if err != nil {
				t.Fatal(err)
			}
			model, cert, err := scan.Render(p)
			if err != nil {
				t.Fatal(err)
			}
			if p.Callee != nil {
				child, proof, err := scan.Render(p.Callee)
				if err != nil {
					t.Fatal(err)
				}
				model = "import Std\nnamespace Child\n" + strings.TrimPrefix(child, "import Std") + proof + "\nend Child\n" + strings.TrimPrefix(model, "import Std")
			}
			cert += "\ntheorem checked : ScanAgreement := scan_validated\n#print axioms checked\n"
			if _, out, err := check.Run(model + cert); err != nil {
				t.Fatalf("baseline: %v %s", err, out)
			}
			mutant := strings.Replace(model, tc.from, tc.to, 1)
			if mutant == model {
				t.Fatalf("missing mutation site %q", tc.from)
			}
			if _, out, err := check.Run(mutant + "\ntheorem checked : True := by trivial\n#print axioms checked\n"); err != nil {
				t.Fatalf("invalid mutant: %v %s", err, out)
			}
			if _, out, err := check.Run(mutant + cert); err == nil || !strings.Contains(out, "error:") {
				t.Fatalf("expected rejected agreement: %v %s", err, out)
			}
		})
	}
}
