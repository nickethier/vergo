package core_test

import (
	"math"
	"math/rand/v2"
	"os"
	"path/filepath"
	"slices"
	"strings"
	"testing"
	"unicode/utf16"
	"unicode/utf8"

	"github.com/nickethier/vergo/internal/core"
)

func TestSignedFrontend(t *testing.T) {
	t.Setenv("GOWORK", "off")
	t.Setenv("GOOS", "linux")
	dir := t.TempDir()
	const source = `package signed

func pair(r rune, n int) (int64, int64) { return int64(r), int64(n) }
func Match(r rune, n int, limit int64) bool {
    a, b := pair(r, n)
    return a < 0 && a <= b && b < limit && limit != -9223372036854775808
}
func ToInt(r rune) int { return int(r) }
func ToRune(n int) rune { return rune(n) }
func Add(r rune) rune { return r + 1 }
func Divide(x int64) int64 { return x / 2 }
func Shift(x uint, n rune) uint { return x << n }
func Unsigned(r rune) uint64 { return uint64(r) }
func Complement(r rune) rune { return ^r }
func Negate(r rune) rune { return -r }
`
	for path, body := range map[string]string{"go.mod": "module signed\ngo 1.26\n", "signed.go": source} {
		if err := os.WriteFile(filepath.Join(dir, path), []byte(body), 0600); err != nil {
			t.Fatal(err)
		}
	}
	for _, arch := range []string{"386", "amd64"} {
		t.Run(arch, func(t *testing.T) {
			t.Setenv("GOARCH", arch)
			var bits int
			min, max := int64(math.MinInt64), int64(math.MaxInt64)
			if arch == "386" {
				bits, min, max = 32, math.MinInt32, math.MaxInt32
			} else {
				bits = 64
			}
			load := func(pkg, name string) *core.Program {
				t.Helper()
				p, err := core.Load(dir, pkg, name)
				if err != nil {
					t.Fatal(err)
				}
				if p.Bits != bits {
					t.Fatalf("loaded %d bits, want %d bits", p.Bits, bits)
				}
				return p
			}
			match, toInt := load(".", "Match"), load(".", "ToInt")
			if !slices.Equal(match.Inputs, []string{"int32", "int", "int64"}) ||
				len(match.Callees) != 1 || !slices.Equal(match.Callees[0].Results, []string{"int64", "int64"}) {
				t.Fatalf("unexpected signed signature or call graph: %+v", match)
			}
			check := func(p *core.Program, expected uint64, inputs ...int64) {
				t.Helper()
				args := make([]core.Value, len(inputs))
				for i, input := range inputs {
					args[i].Word = uint64(input)
				}
				got, err := core.Eval(p, args)
				if err != nil || len(got) != 1 || got[0].Word != expected {
					t.Fatalf("%s%v = %+v, %v, want %d", p.Function, inputs, got, err, expected)
				}
			}
			for _, r := range []rune{math.MinInt32, -1, 0, 1, math.MaxInt32} {
				check(toInt, uint64(r), int64(r))
				for _, n := range []int64{min, -1, 0, 1, max} {
					for _, limit := range []int64{math.MinInt64, -1, 0, 1, math.MaxInt64} {
						var expected uint64
						if r < 0 && int64(r) <= n && n < limit && limit != math.MinInt64 {
							expected = 1
						}
						check(match, expected, int64(r), n, limit)
					}
				}
			}
			if bits == 32 {
				check(load(".", "ToRune"), uint64(math.MaxInt32), math.MaxInt32)
			}
			blocked := map[string]string{
				"Add": "unsupported fixed-width signed arithmetic", "Divide": "unsupported fixed-width signed arithmetic",
				"Shift": "unsupported fixed-width signed arithmetic or shift", "Unsigned": "unsupported conversion",
				"Complement": "unsupported SSA instruction", "Negate": "unsupported SSA instruction",
			}
			if bits == 64 {
				blocked["ToRune"] = "unsupported conversion"
			}
			for fn, want := range blocked {
				if _, err := core.Load(dir, ".", fn); err == nil || !strings.Contains(err.Error(), want) || !strings.Contains(err.Error(), "signed.go:") {
					t.Errorf("%s load error = %v, want source-located %q", fn, err, want)
				}
			}

			validRune := load("unicode/utf8", "ValidRune")
			isSurrogate := load("unicode/utf16", "IsSurrogate")
			checkRune := func(r rune) {
				t.Helper()
				for _, c := range []struct {
					p    *core.Program
					want bool
				}{{validRune, utf8.ValidRune(r)}, {isSurrogate, utf16.IsSurrogate(r)}} {
					var expected uint64
					if c.want {
						expected = 1
					}
					check(c.p, expected, int64(r))
				}
			}
			for _, r := range []rune{math.MinInt32, -1, 0, 0xD7FF, 0xD800, 0xDFFF, 0xE000, 0x10FFFF, 0x110000, math.MaxInt32} {
				checkRune(r)
			}
			rng := rand.New(rand.NewPCG(6, 1))
			for range 128 {
				checkRune(rune(rng.Uint32()))
				checkRune(rune(rng.IntN(0x110001)))
			}
			if _, err := core.Eval(validRune, []core.Value{{Word: math.MaxUint32}}); err == nil {
				t.Fatal("accepted an int32 argument without sign extension")
			}
		})
	}
}

func TestSignedMalformedIR(t *testing.T) {
	arg := func(typ string) *core.Expr { return &core.Expr{Op: "arg", Type: typ} }
	literal := func(typ, value string) *core.Expr { return &core.Expr{Op: "const", Type: typ, Value: value} }
	binary := func(op, typ string, x, y *core.Expr) *core.Expr {
		return &core.Expr{Op: op, Type: typ, Args: []*core.Expr{x, y}}
	}
	convert := func(dst, src string) *core.Expr {
		return &core.Expr{Op: "convert", Type: dst, Args: []*core.Expr{arg(src)}}
	}
	child := &core.Program{Version: 1, Bits: 64, Inputs: []string{"int64"}, Results: []string{"int64"},
		Entry: &core.Node{Kind: "return", Values: []*core.Expr{arg("int64")}}}
	for _, tc := range []struct {
		name, in, out string
		value         *core.Expr
	}{
		{"int32 positive overflow", "int32", "int32", literal("int32", "2147483648")},
		{"int32 negative overflow", "int32", "int32", literal("int32", "-2147483649")},
		{"int64 positive overflow", "int64", "int64", literal("int64", "9223372036854775808")},
		{"int64 negative overflow", "int64", "int64", literal("int64", "-9223372036854775809")},
		{"mixed comparison", "int32", "bool", binary("<", "bool", arg("int32"), literal("int64", "0"))},
		{"comparison result", "int32", "int32", binary("<", "int32", arg("int32"), literal("int32", "0"))},
		{"missing result conversion", "int32", "int64", arg("int32")},
		{"narrowing", "int64", "int32", convert("int32", "int64")},
		{"signed to unsigned", "int64", "uint64", convert("uint64", "int64")},
		{"unsigned to signed", "uint64", "int64", convert("int64", "uint64")},
		{"arithmetic", "int64", "int64", binary("+", "int64", arg("int64"), literal("int64", "1"))},
		{"shift", "uint64", "uint64", binary(">>", "uint64", arg("uint64"), literal("int32", "1"))},
		{"complement", "int32", "int32", &core.Expr{Op: "complement", Type: "int32", Args: []*core.Expr{arg("int32")}}},
		{"callee arg width", "int32", "int64", &core.Expr{Op: "call", Type: "int64", Args: []*core.Expr{arg("int32")}}},
		{"callee result width", "int64", "int32", &core.Expr{Op: "call", Type: "int32", Args: []*core.Expr{arg("int64")}}},
	} {
		t.Run(tc.name, func(t *testing.T) {
			p := &core.Program{
				Version: 1, Bits: 64, Inputs: []string{tc.in}, Results: []string{tc.out},
				Entry: &core.Node{Kind: "return", Values: []*core.Expr{tc.value}},
			}
			if tc.value.Op == "call" {
				p.Callees = []*core.Program{child}
			}
			if err := core.Validate(p); err == nil {
				t.Fatalf("accepted invalid %+v", tc.value)
			}
		})
	}
}
