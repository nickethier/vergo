package core_test

import (
	"math"
	"os"
	"path/filepath"
	"testing"

	"github.com/nickethier/vergo/internal/core"
	"github.com/nickethier/vergo/internal/testutil"
)

// Exercise normalization between operations where checking the final
// result width alone would miss a wrong intermediate sign or truncation.
func TestIntegerComposition(t *testing.T) {
	const source = `package probe
type Small int8
type Addr = uintptr
func Chain(x Small, y int16) (int64,uint32,int8,int16) {
 x++
 y--
 return int64(x), uint32(int8(y)), ^int8(y), -y
}
func Bounds(x int16, y int16, z int16) (int16,int16) {
 return min(x,y,z),max(z,y,x)
}
func identity(x int8) int8 { return x }
func Once(x int8) int8 { return min(identity(x)) }
func Word(x Addr) (uint64,Addr) { return uint64(x+1), ^Addr(0) }
func Discard(x uint16,n int8) uint16 { _ = x << n; return x }
func Divide(x int8,y int8) (int8,int8) { return x/y,x%y }
`
	dir := t.TempDir()
	t.Setenv("GOWORK", "off")
	for path, body := range map[string]string{"go.mod": testutil.GoMod("probe"), "ops.go": source} {
		if err := os.WriteFile(filepath.Join(dir, path), []byte(body), 0600); err != nil {
			t.Fatal(err)
		}
	}
	signed := func(x int64) uint64 { return uint64(x) }
	args := func(xs ...int64) []core.Value {
		out := make([]core.Value, len(xs))
		for i, x := range xs {
			out[i].Word = uint64(x)
		}
		return out
	}
	for _, arch := range []string{"386", "amd64"} {
		t.Run(arch, func(t *testing.T) {
			t.Setenv("GOARCH", arch)
			roots, err := core.LoadRoots(dir, ".", []string{"Chain", "Bounds", "Once", "Word", "Discard", "Divide"})
			if err != nil {
				t.Fatal(err)
			}
			wordMax := uint64(math.MaxUint64)
			if arch == "386" {
				wordMax = math.MaxUint32
			}
			for _, p := range roots {
				switch p.Function {
				case "Chain":
					checkEval(t, p, args(127, -32767), nil, signed(-128), 0, signed(-1), signed(-32768))
					checkEval(t, p, args(0, 256), nil, 1, math.MaxUint32, 0, signed(-255))
					checkEval(t, p, args(128, 0), core.ErrInvalid)
				case "Bounds":
					checkEval(t, p, args(7, -9, 8), nil, signed(-9), 8)
				case "Once":
					if len(p.Entry.Checks) != 1 || p.Entry.Checks[0].Op != "call" {
						t.Fatalf("expected one helper call, got %+v", p.Entry.Checks)
					}
					checkEval(t, p, args(-1), nil, signed(-1))
				case "Word":
					checkEval(t, p, []core.Value{{Word: wordMax}}, nil, 0, wordMax)
				case "Discard":
					checkEval(t, p, args(1, -1), core.ErrNegativeShift)
				case "Divide":
					checkEval(t, p, args(-128, -1), nil, signed(-128), 0)
					checkEval(t, p, args(-7, 3), nil, signed(-2), signed(-1))
					checkEval(t, p, args(1, 0), core.ErrDivideByZero)
				}
			}
		})
	}
}
