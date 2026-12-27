package core_test

import (
	"go/ast"
	"go/parser"
	"go/token"
	"path/filepath"
	"runtime"
	"strconv"
	"strings"
	"testing"

	"github.com/nickethier/vergo/internal/core"
)

// Why the model of each function that the compiler replaces by its own code
// agrees with that code. The model comes from the Go code of the function,
// unless the reason says otherwise.
var intrinsicReasons = map[string]string{
	"crypto/internal/constanttime.Select":      "both return x for any v other than 0, and y for 0",
	"crypto/internal/constanttime.boolToUint8": "the Go code panics, so numberOfBool gives the model",

	"math/big.mulWW": "the Go code calls bits.Mul",

	"math.Abs":         "both clear the sign bit",
	"math.Ceil":        "one integer is the exact result, and both keep the sign of zero",
	"math.Copysign":    "both only change the sign bit",
	"math.FMA":         "both round the exact result once",
	"math.Floor":       "one integer is the exact result, and both keep the sign of zero",
	"math.Round":       "one integer is the exact result, and both keep the sign of zero",
	"math.RoundToEven": "one integer is the exact result, and both keep the sign of zero",
	"math.Trunc":       "one integer is the exact result, and both keep the sign of zero",
	"math.sqrt":        "both round the exact root once",

	"math/bits.Add":   "checkCarry allows only the carries 0 and 1, for which both are exact",
	"math/bits.Add64": "checkCarry allows only the carries 0 and 1, for which both are exact",
	"math/bits.Sub":   "checkCarry allows only the carries 0 and 1, for which both are exact",
	"math/bits.Sub64": "checkCarry allows only the carries 0 and 1, for which both are exact",

	"math/bits.Div":   "both panic if y is 0 or the quotient is too large, and are exact otherwise",
	"math/bits.Div64": "both panic if y is 0 or the quotient is too large, and are exact otherwise",
	"math/bits.Mul":   "both return the exact product",
	"math/bits.Mul64": "both return the exact product",

	"math/bits.Len":             "defined for every input, and 0 for 0",
	"math/bits.Len8":            "defined for every input, and 0 for 0",
	"math/bits.Len16":           "defined for every input, and 0 for 0",
	"math/bits.Len32":           "defined for every input, and 0 for 0",
	"math/bits.Len64":           "defined for every input, and 0 for 0",
	"math/bits.OnesCount":       "defined for every input",
	"math/bits.OnesCount8":      "defined for every input",
	"math/bits.OnesCount16":     "defined for every input",
	"math/bits.OnesCount32":     "defined for every input",
	"math/bits.OnesCount64":     "defined for every input",
	"math/bits.Reverse":         "defined for every input",
	"math/bits.Reverse8":        "defined for every input",
	"math/bits.Reverse16":       "defined for every input",
	"math/bits.Reverse32":       "defined for every input",
	"math/bits.Reverse64":       "defined for every input",
	"math/bits.ReverseBytes16":  "defined for every input",
	"math/bits.ReverseBytes32":  "defined for every input",
	"math/bits.ReverseBytes64":  "defined for every input",
	"math/bits.RotateLeft":      "both rotate by k modulo the size, also for a negative k",
	"math/bits.RotateLeft8":     "both rotate by k modulo the size, also for a negative k",
	"math/bits.RotateLeft16":    "both rotate by k modulo the size, also for a negative k",
	"math/bits.RotateLeft32":    "both rotate by k modulo the size, also for a negative k",
	"math/bits.RotateLeft64":    "both rotate by k modulo the size, also for a negative k",
	"math/bits.TrailingZeros8":  "defined for every input, and the size for 0",
	"math/bits.TrailingZeros16": "defined for every input, and the size for 0",
	"math/bits.TrailingZeros32": "defined for every input, and the size for 0",
	"math/bits.TrailingZeros64": "defined for every input, and the size for 0",
}

// A new Go release can replace more functions. Someone then has to compare the
// Go code of each one with what the compiler generates. The runtime, atomic
// operations and vectors have no model.
func TestIntrinsics(t *testing.T) {
	path := filepath.Join(runtime.GOROOT(), "src", "cmd", "compile", "internal", "ssagen", "intrinsics.go")
	file, err := parser.ParseFile(token.NewFileSet(), path, nil, parser.SkipObjectResolution)
	if err != nil {
		t.Fatal(err)
	}
	found := map[string]bool{}
	ast.Inspect(file, func(n ast.Node) bool {
		c, ok := n.(*ast.CallExpr)
		if !ok || len(c.Args) < 3 {
			return true
		}
		if f, ok := c.Fun.(*ast.Ident); !ok || f.Name != "add" && f.Name != "addF" && f.Name != "alias" {
			return true
		}
		var names [2]string
		for i := range names {
			switch x := c.Args[i].(type) {
			case *ast.BasicLit:
				names[i], _ = strconv.Unquote(x.Value)
			case *ast.Ident:
				if x.Name == "simdPackage" || x.Name == "method" {
					return true
				}
			}
		}
		pkg, name := names[0], names[1]
		if pkg == "" || name == "" {
			t.Errorf("%s has a function whose name this test cannot read", path)
			return true
		}
		if pkg != "runtime" && !strings.HasPrefix(pkg, "internal/runtime/") && pkg != "sync" && pkg != "sync/atomic" && pkg != "simd/archsimd" {
			found[pkg+"."+name] = true
		}
		return true
	})
	for _, name := range []string{"math/bits.Add64", "math/bits.Add", "math.FMA", "crypto/internal/constanttime.boolToUint8"} {
		if !found[name] {
			t.Errorf("%s: not found in %s, so this test may miss others", name, path)
		}
	}
	for name := range found {
		if intrinsicReasons[name] == "" {
			t.Errorf("the compiler replaces %s: say why its Go code agrees, or give it a model", name)
		}
	}
}

func TestCarries(t *testing.T) {
	enterProbeModule(t, `package probe

import "math/bits"

func Arbitrary(a, b, c uint64) (uint64, uint64) { return bits.Add64(a, b, c) }
func Two(a, b uint64) (uint64, uint64)          { return bits.Sub64(a, b, 2) }
func Word(a, b, c uint) (uint, uint)            { return bits.Add(a, b, c) }
func WordSub(a, b, c uint) (uint, uint)         { return bits.Sub(a, b, c) }
func Value(a, b, c uint64) uint64               { f := bits.Add64; s, _ := f(a, b, c); return s }
func Passed(a, b, c uint64) uint64              { return with(a, b, c, bits.Add64) }
func with(a, b, c uint64, f func(a, b, c uint64) (uint64, uint64)) uint64 {
	s, _ := f(a, b, c)
	return s
}
func Joined(b bool, x, y uint64) uint64 {
	c := uint64(0)
	if b {
		c = 2
	}
	s, _ := bits.Add64(x, y, c)
	return s
}
func Starts(xs []uint64, c uint64) (s uint64) {
	for _, x := range xs {
		s, c = bits.Add64(s, x, c)
	}
	return s + c
}
func Changes(xs []uint64) (s uint64) {
	c := uint64(0)
	for _, x := range xs {
		s, _ = bits.Add64(s, x, c)
		c = x
	}
	return s
}
func Itself(x, y, n uint64) uint64 {
	p := n
	for range 2 {
		p = p + n&1
	}
	s, _ := bits.Add64(x, y, p&p)
	return s
}
func RuleSum(a, b, c uint64) bool { s, _ := bits.Add64(a, b, c); return s == a+b+c }

type bit uint64

func One(a, b uint64) (uint64, uint64)        { return bits.Sub64(a, b, 1) }
func Masked(a, b, c uint64) (uint64, uint64)  { return bits.Add64(a, b, c&1) }
func Small(a, b, c uint32) (uint32, uint32)   { return bits.Add32(a, b, c) }
func Chain(a, b, c, d uint) (uint, uint, uint) {
	l, k := bits.Add(a, b, 0)
	h, k := bits.Add(c, d, k)
	return h, l, k
}
func Converted(a, b, c, d uint64) uint64 {
	_, k := bits.Sub64(a, b, 0)
	s, _ := bits.Sub64(c, d, uint64(bit(k)))
	return s
}
func Either(b bool, x, y uint64) uint64 {
	c := uint64(0)
	if b {
		c = 1
	}
	s, _ := bits.Add64(x, y, c)
	return s
}
func Loop(xs []uint64) (s uint64) {
	c := uint64(0)
	for _, x := range xs {
		s, c = bits.Add64(s, x, c)
	}
	return s + c
}
`)
	for _, name := range []string{"Arbitrary", "Two", "Word", "WordSub", "Value", "Passed", "Joined", "Starts", "Changes", "Itself", "RuleSum"} {
		if _, err := core.Load(".", ".", name); err == nil || !strings.Contains(err.Error(), "with a carry that is not clearly 0 or 1, for which Go defines no result") {
			t.Errorf("%s: got %v", name, err)
		}
	}
	for _, name := range []string{"One", "Masked", "Small", "Chain", "Converted", "Either", "Loop"} {
		if p, err := core.Load(".", ".", name); err != nil {
			t.Errorf("%s: %v", name, err)
		} else if core.ModelAssumptions([]*core.Program{p})["carry"] != "" {
			t.Errorf("%s: unexpected assumption about a carry", name)
		}
	}
	// As a target of its own, the function keeps its model and says what its
	// carry must be.
	for _, name := range []string{"Add", "Add64", "Sub", "Sub64"} {
		p, err := core.Load(".", "math/bits", name)
		if err != nil {
			t.Errorf("%s: %v", name, err)
		} else if !strings.Contains(core.ModelAssumptions([]*core.Program{p})["carry"], "must be 0 or 1") {
			t.Errorf("%s: expected an assumption about its carry", name)
		}
	}
}

func TestConstantTime(t *testing.T) {
	enterProbeModule(t, `package probe

import "crypto/subtle"

func ByteEq(a, b uint8) int     { return subtle.ConstantTimeByteEq(a, b) }
func LessOrEq(a, b int) int     { return subtle.ConstantTimeLessOrEq(a, b) }
func Select(v, a, b int) int    { return subtle.ConstantTimeSelect(v, a, b) }
`)
	for name, runs := range map[string]map[[3]uint64]uint64{
		"ByteEq":   {{7, 7}: 1, {7, 8}: 0},
		"LessOrEq": {{1, 2}: 1, {2, 2}: 1, {3, 2}: 0},
		"Select":   {{1, 5, 6}: 5, {0, 5, 6}: 6, {9, 5, 6}: 5},
	} {
		p := evalLoad(t, ".", ".", name)
		for in, want := range runs {
			var args []core.Value
			for i := range p.Inputs {
				args = append(args, core.Value{Word: in[i]})
			}
			got, err := core.Eval(p, args)
			if err != nil || len(got) != 1 || got[0].Word != want {
				t.Errorf("%s%v: got %v, %v, want %d", name, in, got, err, want)
			}
		}
	}
	if _, err := core.Load(".", "crypto/internal/constanttime", "boolToUint8"); err == nil || !strings.Contains(err.Error(), "the compiler replaces the body") {
		t.Errorf("boolToUint8: got %v", err)
	}
}
