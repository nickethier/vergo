package word

import (
	"fmt"
	"math/bits"
	"os"
	"os/exec"
	"path/filepath"
	"strings"
	"testing"

	"github.com/nickethier/vergo/internal/check"
)

func TestAdd64(t *testing.T) {
	for _, arch := range []string{"amd64", "386"} {
		t.Run(arch, func(t *testing.T) {
			t.Setenv("GOOS", "linux")
			t.Setenv("GOARCH", arch)
			p, err := Load(".", "math/bits", "Add64")
			if err != nil {
				t.Fatal(err)
			}
			if (arch == "amd64" && p.Bits != 64) || (arch == "386" && p.Bits != 32) {
				t.Fatal("wrong architecture")
			}
			model, cert, err := Render(p)
			if err != nil {
				t.Fatal(err)
			}
			var examples strings.Builder
			values := []uint64{0, 1, 2, 1<<63 - 1, 1 << 63, 1<<63 + 1, ^uint64(1), ^uint64(0)}
			for _, x := range values {
				for _, y := range values {
					for _, c := range []uint64{0, 1} {
						s, carry := bits.Add64(x, y, c)
						a, b, err := Eval(p, x, y, c)
						if err != nil || s != a || carry != b {
							t.Fatalf("Add64(%d,%d,%d) = (%d,%d), IR (%d,%d) %v", x, y, c, s, carry, a, b, err)
						}
						if x == y || x == ^y {
							fmt.Fprintf(&examples, "example : implementation %d %d %d = (%d, %d) := by decide\n", x, y, c, s, carry)
						}
					}
				}
			}
			if _, err := exec.LookPath("lean"); err != nil {
				t.Skip("Lean required")
			}
			proof, err := os.ReadFile("../../examples/ordered/Add64.proof")
			if err != nil {
				t.Fatal(err)
			}
			tactics, err := check.Tactics(string(proof))
			if err != nil {
				t.Fatal(err)
			}
			src := model + cert + Spec() + "\ntheorem checked : Agreement ∧ Contract := by\n  refine ⟨validated, ?_⟩\n  unfold Contract\n  " + tactics + "\n" + examples.String() + "#print axioms checked\n"
			if _, out, err := check.Run(src); err != nil {
				t.Fatal(err, out)
			}
		})
	}
}

func TestTupleOrder(t *testing.T) {
	dir := t.TempDir()
	t.Setenv("GOWORK", "off")
	for file, body := range map[string]string{
		"go.mod": "module swapped\ngo 1.26\n",
		"swapped.go": `package swapped
 func Add(x,y,c uint64)(uint64,uint64){
 s:=x+y+c
 high:=((x&y)|((x|y)&^s))>>63
 return high,s
 }`,
	} {
		if err := os.WriteFile(filepath.Join(dir, file), []byte(body), 0600); err != nil {
			t.Fatal(err)
		}
	}
	p, err := Load(dir, ".", "Add")
	if err != nil {
		t.Fatal(err)
	}
	x, y, err := Eval(p, ^uint64(0), 1, 0)
	if err != nil || x != 1 || y != 0 {
		t.Fatalf("swapped tuple got %d %d: %v", x, y, err)
	}
	if _, err := exec.LookPath("lean"); err != nil {
		t.Skip("Lean required")
	}
	model, cert, err := Render(p)
	if err != nil {
		t.Fatal(err)
	}
	src := model + cert + "\ntheorem checked : Agreement ∧ implementation 18446744073709551615 1 0 = (1,0) := ⟨validated, by decide⟩\n#print axioms checked\n"
	if _, out, err := check.Run(src); err != nil {
		t.Fatal(err, out)
	}
}
