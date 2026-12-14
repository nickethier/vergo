package core_test

import (
	"errors"
	"fmt"
	"os"
	"os/exec"
	"path/filepath"
	"testing"

	"github.com/nickethier/vergo/internal/check"
	"github.com/nickethier/vergo/internal/core"
)

func TestSignatureComposition(t *testing.T) {
	dir := receiverFixture(t)
	if err := os.Mkdir(filepath.Join(dir, "lib"), 0700); err != nil {
		t.Fatal(err)
	}
	for name, src := range map[string]string{
		"lib/helper.go": `package lib
func Empty(){}
func At(i int, xs []uint64) uint64 {return xs[i]}
func Require(x uint64){ if x==0 {panic("zero")} }
func Four(x,y uint64) (uint64,bool,uint64,bool){ return y,x<y,x,x==y }
`,
		"combine.go": `package probe
import "probe/lib"
func Empty(){lib.Empty()}
func Mixed() (uint64,bool,uint64,bool) {a,b,c,d:=lib.Four(3,7);return c,d,a,b}
func Discard(i int,xs []uint64) {lib.At(i,xs)}
func Check(i int,xs []uint64) bool {
 if i<0 {return false}
 x:=lib.At(i,xs)
 lib.Require(x)
 return x==lib.At(0,xs)
}
`,
	} {
		if err := os.WriteFile(filepath.Join(dir, name), []byte(src), 0600); err != nil {
			t.Fatal(err)
		}
	}
	for _, arch := range []string{"amd64", "386"} {
		t.Run(arch, func(t *testing.T) {
			t.Setenv("GOARCH", arch)
			for _, tc := range []struct {
				name, lean string
				args       []core.Value
				outcome    error
				expected   []uint64
			}{
				{"Empty", " == ()", nil, nil, nil},
				{"Mixed", " == (3,false,7,true)", nil, nil, []uint64{3, 0, 7, 1}},
				{"Discard", " 2 [9] == none", []core.Value{{Word: 2}, {Slice: []uint64{9}}}, core.ErrInvalid, nil},
				{"Check", " 1 [5,0] == none", []core.Value{{Word: 1}, {Slice: []uint64{5, 0}}}, core.ErrPanic, nil},
			} {
				t.Run(tc.name, func(t *testing.T) {
					p, err := core.Load(dir, ".", tc.name)
					if err != nil {
						t.Fatal(err)
					}
					result, err := core.Eval(p, tc.args)
					if !errors.Is(err, tc.outcome) || len(result) != len(tc.expected) {
						t.Fatalf("got %v %v", result, err)
					}
					for i, v := range tc.expected {
						if result[i].Word != v {
							t.Fatalf("result %d: %v", i, result[i])
						}
					}
					model, abi, err := core.RenderWithInterface(p, "auto")
					if err != nil {
						t.Fatal(err)
					}
					if abi.Writable || abi.MayPanic != (tc.outcome != nil) || len(abi.Results) != len(p.Results) {
						t.Fatal(abi)
					}
					if _, err := exec.LookPath("lean"); err != nil {
						return
					}
					for _, fn := range []string{"implementation", "interpreted"} {
						model += fmt.Sprintf("\n#guard %s%s\n", fn, tc.lean)
						if tc.name == "Check" {
							model += fmt.Sprintf("#guard %s (-1) [] == some false\n#guard %s 0 [] == none\n#guard %s 0 [3] == some true\n", fn, fn, fn)
						}
					}
					if _, out, err := check.Run(model + pageOracleAudit); err != nil {
						t.Fatalf("%v %.1000s", err, out)
					}
				})
			}
		})
	}
}
