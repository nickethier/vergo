package core_test

import (
	"os"
	"os/exec"
	"testing"

	"github.com/nickethier/vergo/internal/check"
)

// This audits the research model separately from the Go proof matrix.
func TestInsertionPrototype(t *testing.T) {
	if _, err := exec.LookPath("lean"); err != nil {
		t.Skip("Lean required")
	}
	var modules []check.Module
	for _, name := range []string{"InsertionFuel", "InsertionStep", "Insertion"} {
		dir := "../contracts/"
		if name == "Insertion" {
			dir = "../../research/m4/"
		}
		src, err := os.ReadFile(dir + name + ".lean")
		if err != nil {
			t.Fatal(err)
		}
		modules = append(modules, check.Module{Name: name, Source: string(src)})
	}
	modules = append(modules, check.Module{Name: "Audit", Source: `import Insertion
open M4.Insertion M4.InsertionStep
theorem checked (xs : List Nat) (lo hi : Nat) (ordered : lo ≤ hi) (valid : hi ≤ xs.length) :
    ∃ ys, run lo hi ((hi-lo+1)^2) (.outer (lo+1)) xs = some ys ∧
      SortedSegment ys lo hi ∧ ys.Perm xs ∧
      ∀ k, k < lo ∨ hi ≤ k → ys[k]? = xs[k]? :=
  sort_correct xs lo hi ordered valid
#print axioms checked
`})
	if _, out, err := check.RunModules(modules); err != nil {
		t.Fatalf("%v\n%s", err, out)
	}
}
