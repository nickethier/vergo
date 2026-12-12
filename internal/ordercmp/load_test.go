package ordercmp

import (
	"os"
	"os/exec"
	"path/filepath"
	"strings"
	"testing"

	"github.com/nickethier/vergo/internal/check"
)

// An inverted self-comparison is a valid SSA translation but a bad predicate.
// Changing only the predicate must invalidate the parent proof.
func TestPredicateDependency(t *testing.T) {
	dir := t.TempDir()
	t.Setenv("GOWORK", "off")
	write := func(file, body string) {
		t.Helper()
		if err := os.WriteFile(filepath.Join(dir, file), []byte(body), 0600); err != nil {
			t.Fatal(err)
		}
	}
	write("go.mod", "module predicate\ngo 1.26\n")
	const src = `package predicate
 func nan[T comparable](v T) bool {return v != v}
 func Before[T ~uint64](x,y T) bool {return nan(x) || x < y}
 func Loop(x,y uint64) bool {for x<y{x++};return false}
 func Recur(x,y uint64) bool{return Recur(y,x)}
 `
	write("p.go", src)
	for _, fn := range []string{"Loop", "Recur", "Missing"} {
		if _, err := Load(dir, ".", fn); err == nil {
			t.Fatal("accepted", fn)
		}
	}
	p, err := Load(dir, ".", "Before")
	if err != nil {
		t.Fatal(err)
	}
	// For a self-equal predicate, return true regardless of operand order.
	write("p.go", strings.Replace(src, "v != v", "v == v", 1))
	q, err := Load(dir, ".", "Before")
	if err != nil {
		t.Fatal(err)
	}
	if p.Predicate.Op == q.Predicate.Op {
		t.Fatal("lost predicate")
	}
	if _, err := exec.LookPath("lean"); err != nil {
		t.Skip("Lean required")
	}
	model, cert, err := Render(q)
	if err != nil {
		t.Fatal(err)
	}
	witness := "\ntheorem checked : Agreement ∧ implementation 1 1 = true := ⟨validated, by decide⟩\n#print axioms checked\n"
	if _, out, err := check.Run(model + cert + witness); err != nil {
		t.Fatal(err, out)
	}
}
