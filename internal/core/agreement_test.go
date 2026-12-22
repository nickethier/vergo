package core_test

import (
	"os/exec"
	"strings"
	"testing"

	"github.com/nickethier/vergo/internal/check"
	"github.com/nickethier/vergo/internal/core"
)

// The altered implementation must still type-check by itself. Keep the
// original quoted program and demand that Lean reject their agreement.
func TestAgreementMutants(t *testing.T) {
	if _, err := exec.LookPath("lean"); err != nil {
		t.Skip("Lean required")
	}
	for _, tc := range []struct{ name, dir, pkg, fn, kind, before, after string }{
		{"swap", ".", "../../examples/sum", "Sum8", "byte-loop", ".next ((s0 + s1) % 256) ((s1 + 1) % 256)", ".next ((s1 + 1) % 256) ((s0 + s1) % 256)"},
		{"entry", ".", "../../examples/sum", "Sum8", "byte-loop", ".next 0 0", ".next 1 0"},
		{"panic", ".", "slices", "Min", "min", "then .panic", "then .invalid"},
		{"reduction", ".", "slices", "Max", "max", "max acc", "min acc"},
		{"miss", ".", "slices", "Index", "index", ".done (-1)", ".done 0"},
		{"guard", ".", "../../examples/search", "LowerBound", "lower-bound", "lo < hi", "lo ≤ hi"},
		{"division", ".", "../../examples/scalars", "Quot", "scalar", "x1 = 0", "x1 = 1"},
		{"typed-write", typedWriterFixture, ".", "Share", "auto", ".set x1.toNat x2", ".set x1.toNat 0"},
		{"dot-product", compositeFixture, ".", "Dot[[2]uint16,uint16]", "auto", ") * (", ") + ("},
	} {
		t.Run(tc.name, func(t *testing.T) {
			src, err := core.Render(core.ClearInputNames(evalLoad(t, tc.dir, tc.pkg, tc.fn)), tc.kind)
			if err != nil {
				t.Fatal(err)
			}
			i := strings.LastIndex(src, "-- Agreement certificate")
			if i < 0 || !strings.Contains(src[:i], tc.before) {
				t.Fatal("missing mutation site")
			}
			mutant := strings.Replace(src[:i], tc.before, tc.after, 1)
			if _, out, err := check.Run(mutant + "\ntheorem checked : True := trivial\n#print axioms checked\n"); err != nil {
				t.Fatalf("ill-typed mutant %v %.300s", err, out)
			}
			if _, out, err := check.Run(mutant + src[i:] + "\ntheorem checked : Agreement := validated\n#print axioms checked\n"); err == nil || !strings.Contains(out, "error:") {
				t.Fatalf("expected failed agreement %v %.300s", err, out)
			}
		})
	}
}
