package core_test

import (
	"encoding/json"
	"fmt"
	"os"
	"os/exec"
	"path/filepath"
	"slices"
	"testing"

	"github.com/nickethier/vergo/internal/check"
	"github.com/nickethier/vergo/internal/core"
	"github.com/nickethier/vergo/internal/testutil"
)

func enterProbeModule(t *testing.T, source string) {
	t.Helper()
	t.Setenv("GOWORK", "off")
	dir := t.TempDir()
	for name, body := range map[string]string{"go.mod": testutil.GoMod("example.org/probe"), "probe.go": source} {
		if err := os.WriteFile(filepath.Join(dir, name), []byte(body), 0600); err != nil {
			t.Fatal(err)
		}
	}
	t.Chdir(dir)
}

// The same Go addition must survive changes to unused parameters, helper
// boundaries, generic specialization, identity calls and serialization.
func TestIntArithmeticInvariant(t *testing.T) {
	enterProbeModule(t, `package main
func Plain(a,b int) int {return a+b}
func Unused(xs []uint64,a,b int) int {return a+b}
func Helper(xs []uint64,a,b int) int {return Plain(a,b)}
func Identity(xs []uint64,a,b int) int {return func(x int)int{return x}(a+b)}
func Generic[T ~int](xs []uint64,a,b T) T { return a+b }
func Mixed(xs []uint64,a,b int) int {if "abc"[b]=='x' {return 0};return a+b}
func main() {
 a:=int(^uint(0)>>1)
 println(Plain(a,1),Unused(nil,a,1),Helper(nil,a,1),Mixed(nil,a,1),Identity(nil,a,1),Generic[int](nil,a,1))
}`)
	t.Setenv("GOOS", "linux")
	for arch, bits := range map[string]int{"386": 32, "amd64": 64} {
		t.Run(arch, func(t *testing.T) {
			t.Setenv("GOARCH", arch)
			raw, err := exec.Command("go", "run", ".").CombinedOutput()
			if err != nil {
				t.Fatalf("%v: %s", err, raw)
			}
			var native [6]int64
			if _, err := fmt.Sscan(string(raw), &native[0], &native[1], &native[2], &native[3], &native[4], &native[5]); err != nil {
				t.Fatal(err)
			}
			maxInt := int64(1)<<(bits-1) - 1
			for i, name := range []string{"Plain", "Unused", "Helper", "Mixed", "Identity", "Generic[int]"} {
				p := evalLoad(t, ".", ".", name)
				args := []core.Value{{Word: uint64(maxInt)}, {Word: 1}}
				input := fmt.Sprintf("%d 1", maxInt)
				want := fmt.Sprintf("(%d)", native[i])
				if name != "Plain" {
					args = append([]core.Value{{}}, args...)
					input = "[] " + input
					if name == "Mixed" {
						want = ".done " + want
					} else {
						want = "some " + want
					}
				}
				encoded, err := json.Marshal(p)
				if err != nil {
					t.Fatal(err)
				}
				var restored core.Program
				if err := json.Unmarshal(encoded, &restored); err != nil {
					t.Fatal(err)
				}
				for _, program := range []*core.Program{p, &restored} {
					got, err := core.Execute(program, args)
					if program.Bits != bits || native[i] != -maxInt-1 || err != nil || got.Status != core.Returned || len(got.Results) != 1 || int64(got.Results[0].Word) != native[i] {
						t.Fatalf("%s: got %+v, %v; native %v", name, got, err, native[i])
					}
					if name == "Mixed" {
						bad := slices.Clone(args)
						bad[2].Word = 3
						if fault, err := core.Execute(program, bad); err != nil || fault.Status != core.Panicked || fault.Cause != core.ErrBounds {
							t.Fatalf("index fault: %+v, %v", fault, err)
						}
					}
				}
				model, err := core.Render(&restored, "auto")
				if err != nil {
					t.Fatal(err)
				}
				if _, err := exec.LookPath("lean"); err == nil {
					probe := fmt.Sprintf("\ntheorem checked : implementation %s = %s := by decide\nexample : interpreted %s = %s := by decide\n#print axioms checked\n", input, want, input, want)
					if _, out, err := check.Run(model + probe); err != nil {
						t.Fatalf("%s: %v\n%.1500s", name, err, out)
					}
				}
			}
		})
	}
}
