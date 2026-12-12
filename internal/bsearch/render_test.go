package bsearch

import (
	"os"
	"os/exec"
	"path/filepath"
	"strings"
	"testing"

	"github.com/nickethier/vergo/internal/check"
	"github.com/nickethier/vergo/internal/ordercmp"
)

func TestBinarySearch(t *testing.T) {
	if _, err := exec.LookPath("lean"); err != nil {
		t.Skip("Lean required")
	}
	p, err := Load(".", "slices", "BinarySearch")
	if err != nil {
		t.Fatal(err)
	}
	cmp, err := ordercmp.Load(".", "cmp", "Less")
	if err != nil {
		t.Fatal(err)
	}
	cm, cc, err := ordercmp.Render(cmp)
	if err != nil {
		t.Fatal(err)
	}
	proof := func(name string) string {
		data, err := os.ReadFile("../../examples/ordered/" + name + ".proof")
		if err != nil {
			t.Fatal(err)
		}
		body, err := check.Tactics(string(data))
		if err != nil {
			t.Fatal(err)
		}
		return "\ntheorem proved : Contract := by\n  unfold Contract\n  " + body + "\n"
	}
	pre := "import Std\nnamespace Cmp\n" + strings.TrimPrefix(cm, "import Std") + cc + ordercmp.Spec("less") + proof("Less") + "end Cmp\n"
	m, c, err := Render(p)
	if err != nil {
		t.Fatal(err)
	}
	source := pre + strings.TrimPrefix(m, "import Std") + c + Spec(p.Bits) + proof("BinarySearch") + "\ntheorem checked : Contract ∧ Agreement ∧ Cmp.Agreement := ⟨proved, validated, Cmp.validated⟩\n#print axioms checked\n"
	if _, out, err := check.Run(source); err != nil {
		t.Fatalf("%v %s", err, out)
	}
	// A comparison that advances past ties still has a coherent translation,
	// but returns the wrong insertion position and membership on duplicates.
	nonStrict := "import Std\nnamespace Cmp\ndef implementation (x y : Nat) := decide (x ≤ y)\nend Cmp\n"
	witness := "\ntheorem checked : Agreement ∧ implementation [1,3,3,9] 3 = some (3,false) := ⟨validated, by decide⟩\n#print axioms checked\n"
	if _, out, err := check.Run(nonStrict + strings.TrimPrefix(m, "import Std") + c + witness); err != nil {
		t.Fatalf("tie mutant: %v %s", err, out)
	}

}

// A changed Go exit test can be translated faithfully while admitting a
// read at len(xs). Removing the test altogether must fail extraction.
func TestSearchMutations(t *testing.T) {
	dir := t.TempDir()
	t.Setenv("GOWORK", "off")
	for file, body := range map[string]string{
		"go.mod": "module searchtest\ngo 1.26\n",
		"search.go": `package searchtest
import "cmp"
func nan[T cmp.Ordered](x T) bool { return x != x }
func BadEdge(xs []uint64, k uint64) (int,bool) {
 n:=len(xs)
 a,b:=0,n
 for a<b {
  m:=int(uint(a+b)>>1)
  if cmp.Less(xs[m],k){a=m+1}else{b=m}
 }
 return a,a<=n && (xs[a]==k || nan(xs[a]) && nan(k))
}
func NoGuard(xs []uint64,k uint64)(int,bool) {
 n:=len(xs)
 a,b:=0,n
 for a<b {
  m:=int(uint(a+b)>>1)
  if cmp.Less(xs[m],k){a=m+1}else{b=m}
 }
 return a,xs[a]==k || nan(xs[a]) && nan(k)
}
`,
	} {
		if err := os.WriteFile(filepath.Join(dir, file), []byte(body), 0600); err != nil {
			t.Fatal(err)
		}
	}
	if _, err := Load(dir, ".", "NoGuard"); err == nil {
		t.Fatal("unguarded final read accepted")
	}
	p, err := Load(dir, ".", "BadEdge")
	if err != nil || p.ExitTest != "<=" {
		t.Fatalf("exit mutation lost: %+v %v", p, err)
	}
	if _, err := exec.LookPath("lean"); err != nil {
		t.Skip("Lean required")
	}
	model, cert, err := Render(p)
	if err != nil {
		t.Fatal(err)
	}
	prefix := "import Std\nnamespace Cmp\ndef implementation (x y : Nat) := decide (x < y)\nend Cmp\n"
	model = prefix + strings.TrimPrefix(model, "import Std")
	claim := "\ntheorem checked : Agreement ∧ implementation [] 0 = none := ⟨validated, by decide⟩\n#print axioms checked\n"
	if _, out, err := check.Run(model + cert + claim); err != nil {
		t.Fatalf("invalid read should return none: %v %s", err, out)
	}
	// Holding the quotation fixed must reject an incorrect midpoint shift.
	mutant := strings.Replace(model, "/ 2", "/ 4", 1)
	if mutant == model {
		t.Fatal("midpoint mutation missed")
	}
	if _, out, err := check.Run(mutant + "\ntheorem checked : implementation [1,3,3] 1 = some (0,true) := by decide\n#print axioms checked\n"); err != nil {
		t.Fatalf("mutant did not compile: %v %s", err, out)
	}
	if _, out, err := check.Run(mutant + cert + claim); err == nil || !strings.Contains(out, "unsolved goals") {
		t.Fatalf("wrong shift should fail agreement: %v %s", err, out)
	}
}
