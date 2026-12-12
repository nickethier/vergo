package loop

import (
	"os"
	"os/exec"
	"path/filepath"
	"strings"
	"testing"

	"github.com/nickethier/vergo/examples/search"
	"github.com/nickethier/vergo/internal/check"
)

func helperProgram(t *testing.T) *Program {
	t.Helper()
	p, err := Load(".", "../../examples/search", "LowerBoundHelper")
	if err != nil {
		t.Fatal(err)
	}
	if p.Helper == nil || p.Helper.Name != "Midpoint" || p.Helper.Body.Kind != "+" {
		t.Fatalf("actual helper missing: %+v", p.Helper)
	}
	return p
}

func TestHelperEval(t *testing.T) {
	p := helperProgram(t)
	for _, xs := range [][]uint64{nil, {0}, {1, 1, 3, 10}, {0, 20, ^uint64(0)}} {
		for _, key := range []uint64{0, 1, 2, 3, 10, 20, ^uint64(0)} {
			got, err := Eval(p, xs, key)
			want := search.LowerBoundHelper(xs, key)
			if err != nil || got != want {
				t.Fatalf("%v %v: got %d %v want %d", xs, key, got, err, want)
			}
		}
	}
	if _, err := RenderWithHelper(p, ""); err == nil {
		t.Fatal("expected missing proof error")
	}
	p.Helper.Body = &Expr{Kind: "len", Type: "int"}
	if Validate(p) == nil {
		t.Fatal("helper captured caller slice")
	}
}

func TestMidpointProof(t *testing.T) {
	if _, err := exec.LookPath("lean"); err != nil {
		t.Skip("Lean 4.22 required")
	}
	proof := func(name string) string {
		b, err := os.ReadFile("../../examples/search/" + name + ".proof")
		if err != nil {
			t.Fatal(err)
		}
		a, err := check.Tactics(string(b))
		if err != nil {
			t.Fatal(err)
		}
		return a
	}
	midpoint := proof("Midpoint")
	caller := `
theorem checked : ∀ (xs : List Nat) (key : Nat), xs.length < indexLimit → xs.Pairwise (· ≤ ·) → ∃ i, implementation xs key = some i ∧ i ≤ xs.length ∧ (∀ j : Fin xs.length, j.val < i → xs[j.val] < key) ∧ (∀ j : Fin xs.length, i ≤ j.val → key ≤ xs[j.val]) := by
  ` + proof(`LowerBoundHelper`) + `
#print axioms checked
`
	for _, arch := range []string{"amd64", "386"} {
		t.Setenv("GOARCH", arch)
		t.Setenv("GOOS", "linux")
		p := helperProgram(t)
		src, err := RenderWithHelper(p, midpoint)
		if err != nil {
			t.Fatal(err)
		}
		if _, out, e := check.Run(src + caller); e != nil {
			t.Fatalf("helper proof on %s: %v %s\n%s", arch, e, out, src+caller)
		}
	}
	p := helperProgram(t)
	bare, err := Render(p)
	if err != nil {
		t.Fatal(err)
	}
	if _, out, e := check.Run(bare + caller); e == nil || !strings.Contains(out, "midpoint_summary") {
		t.Fatalf("missing summary: %v %s", e, out)
	}
	// A different pivot still gives a well-typed implementation. It must fail
	// the exact midpoint contract, even if binary search would still be correct.
	src, err := os.ReadFile("../../examples/search/helper.go")
	if err != nil {
		t.Fatal(err)
	}
	dir := t.TempDir()
	if e := os.WriteFile(filepath.Join(dir, "go.mod"), []byte("module example.com/helpers\n\ngo 1.26.0\n"), 0600); e != nil {
		t.Fatal(e)
	}
	mutated := strings.Replace(string(src), "/2", "/3", 1)
	if e := os.WriteFile(filepath.Join(dir, "helper.go"), []byte(mutated), 0600); e != nil {
		t.Fatal(e)
	}
	m, err := Load(dir, ".", "LowerBoundHelper")
	if err != nil {
		t.Fatal(err)
	}
	mutatedLean, err := RenderWithHelper(m, midpoint)
	if err != nil {
		t.Fatal(err)
	}
	if !strings.Contains(mutatedLean, "/ 3") {
		t.Fatal("helper change not extracted")
	}
	if _, out, e := check.Run(mutatedLean + caller); e == nil || !strings.Contains(out, "error:") {
		t.Fatalf("accepted wrong midpoint: %v %s", e, out)
	}
	actual, err := Render(m)
	if err != nil {
		t.Fatal(err)
	}
	if _, out, e := check.Run(actual + "\ntheorem checked : midpoint 0 2 = some 0 ∧ midpoint 0 2 ≠ some 1 := by decide\n#print axioms checked\n"); e != nil {
		t.Fatalf("missing midpoint witness: %v %s", e, out)
	}
}

func TestUnsupportedHelperShapes(t *testing.T) {
	original, err := os.ReadFile("../../examples/search/helper.go")
	if err != nil {
		t.Fatal(err)
	}
	t.Setenv("GOWORK", "off")
	for _, tc := range []struct{ name, old, new string }{
		{"reversed arguments", "m := Midpoint(lo, hi)", "m := Midpoint(hi, lo)"},
		{"dynamic divisor", "(hi-lo)/2", "(hi-lo)/lo"},
		{"conditional body", "return lo +", "if hi == lo { return lo }; return lo +"},
		{"unused partial result", "return lo +", "_ = hi + lo; return lo +"},
		{"global read", "return lo +", "return global +"},
		{"repeated call", "m := Midpoint(lo, hi)", "m := Midpoint(lo, hi) + Midpoint(lo, hi)"},
	} {
		t.Run(tc.name, func(t *testing.T) {
			dir := t.TempDir()
			changed := strings.Replace(string(original), tc.old, tc.new, 1)
			if changed == string(original) {
				t.Fatal("missing mutation site")
			}
			for file, data := range map[string]string{"go.mod": "module example.org/reject\n\ngo 1.26.0\n", "helper.go": changed + "\nvar global int\n"} {
				if err := os.WriteFile(filepath.Join(dir, file), []byte(data), 0600); err != nil {
					t.Fatal(err)
				}
			}
			cmd := exec.Command("go", "build", ".")
			cmd.Dir = dir
			if out, e := cmd.CombinedOutput(); e != nil {
				t.Fatalf("invalid fixture %v %s", e, out)
			}
			if _, err := Load(dir, ".", "LowerBoundHelper"); err == nil {
				t.Fatal("unsupported call accepted")
			}
		})
	}
}
