package core_test

import (
	"errors"
	"fmt"
	"math"
	"os"
	"path/filepath"
	"testing"

	"github.com/nickethier/vergo/internal/core"
	"github.com/nickethier/vergo/internal/testutil"
)

const fuzzIntegerSource = `package fuzzint

func AddI32(a, b int32) int32        { return a + b }
func SubI16(a, b int16) int16        { return a - b }
func MulI8(a, b int8) int8           { return a * b }
func DivRemI64(a, b int64) (int64, int64) { return a / b, a % b }
func DivRemU32(a, b uint32) (uint32, uint32) { return a / b, a % b }
func BitClearU16(a, b uint16) uint16 { return a &^ b }
func ShlI32(a int32, s int8) int32   { return a << s }
func ShrI32(a int32, s int8) int32   { return a >> s }
func ShrU64(a uint64, s int8) uint64 { return a >> s }
func NarrowWiden(a int64) int32      { return int32(int16(uint8(a))) }
`

// FuzzIntegerEvalDifferential checks that Vergo's IR evaluator agrees with
// native Go integer semantics (including wraparound, division by zero,
// MinInt / -1, and negative/oversized shift counts).
func FuzzIntegerEvalDifferential(f *testing.F) {
	dir := f.TempDir()
	if err := os.WriteFile(filepath.Join(dir, "go.mod"), []byte(testutil.GoMod("example.org/fuzzint")), 0600); err != nil {
		f.Fatal(err)
	}
	if err := os.WriteFile(filepath.Join(dir, "fuzzint.go"), []byte(fuzzIntegerSource), 0600); err != nil {
		f.Fatal(err)
	}
	names := []string{
		"AddI32", "SubI16", "MulI8", "DivRemI64", "DivRemU32",
		"BitClearU16", "ShlI32", "ShrI32", "ShrU64", "NarrowWiden",
	}
	roots, err := core.LoadRoots(dir, ".", names)
	if err != nil {
		f.Fatalf("load fuzz integer probes: %v", err)
	}
	progs := make(map[string]*core.Program, len(names))
	for i, name := range names {
		progs[name] = roots[i]
	}

	// Seed boundary inputs.
	f.Add(uint8(0), int64(math.MaxInt32), int64(1), int8(0))
	f.Add(uint8(3), int64(math.MinInt64), int64(-1), int8(0))
	f.Add(uint8(3), int64(7), int64(0), int8(0))
	f.Add(uint8(4), int64(10), int64(0), int8(0))
	f.Add(uint8(6), int64(-1), int64(0), int8(-1))
	f.Add(uint8(7), int64(-1), int64(0), int8(31))
	f.Add(uint8(7), int64(-1), int64(0), int8(32))
	f.Add(uint8(8), int64(-1), int64(0), int8(64))
	f.Add(uint8(9), int64(-129), int64(0), int8(0))

	f.Fuzz(func(t *testing.T, op uint8, a, b int64, shift int8) {
		switch op % 10 {
		case 0:
			got, err := core.Eval(progs["AddI32"], []core.Value{{Word: uint64(int64(int32(a)))}, {Word: uint64(int64(int32(b)))}})
			want := int32(a) + int32(b)
			if err != nil || len(got) != 1 || int32(int64(got[0].Word)) != want {
				t.Fatalf("AddI32(%d, %d) = %v, %v; want %d", int32(a), int32(b), got, err, want)
			}
		case 1:
			got, err := core.Eval(progs["SubI16"], []core.Value{{Word: uint64(int64(int16(a)))}, {Word: uint64(int64(int16(b)))}})
			want := int16(a) - int16(b)
			if err != nil || len(got) != 1 || int16(int64(got[0].Word)) != want {
				t.Fatalf("SubI16(%d, %d) = %v, %v; want %d", int16(a), int16(b), got, err, want)
			}
		case 2:
			got, err := core.Eval(progs["MulI8"], []core.Value{{Word: uint64(int64(int8(a)))}, {Word: uint64(int64(int8(b)))}})
			want := int8(a) * int8(b)
			if err != nil || len(got) != 1 || int8(int64(got[0].Word)) != want {
				t.Fatalf("MulI8(%d, %d) = %v, %v; want %d", int8(a), int8(b), got, err, want)
			}
		case 3:
			got, err := core.Eval(progs["DivRemI64"], []core.Value{{Word: uint64(a)}, {Word: uint64(b)}})
			if b == 0 {
				if !errors.Is(err, core.ErrDivideByZero) {
					t.Fatalf("DivRemI64(%d, 0): got %v, %v; want ErrDivideByZero", a, got, err)
				}
				return
			}
			wantQ, wantR := a/b, a%b
			if err != nil || len(got) != 2 || int64(got[0].Word) != wantQ || int64(got[1].Word) != wantR {
				t.Fatalf("DivRemI64(%d, %d) = %v, %v; want (%d, %d)", a, b, got, err, wantQ, wantR)
			}
		case 4:
			ua, ub := uint32(a), uint32(b)
			got, err := core.Eval(progs["DivRemU32"], []core.Value{{Word: uint64(ua)}, {Word: uint64(ub)}})
			if ub == 0 {
				if !errors.Is(err, core.ErrDivideByZero) {
					t.Fatalf("DivRemU32(%d, 0): got %v, %v; want ErrDivideByZero", ua, got, err)
				}
				return
			}
			wantQ, wantR := ua/ub, ua%ub
			if err != nil || len(got) != 2 || uint32(got[0].Word) != wantQ || uint32(got[1].Word) != wantR {
				t.Fatalf("DivRemU32(%d, %d) = %v, %v; want (%d, %d)", ua, ub, got, err, wantQ, wantR)
			}
		case 5:
			ua, ub := uint16(a), uint16(b)
			got, err := core.Eval(progs["BitClearU16"], []core.Value{{Word: uint64(ua)}, {Word: uint64(ub)}})
			want := ua &^ ub
			if err != nil || len(got) != 1 || uint16(got[0].Word) != want {
				t.Fatalf("BitClearU16(%d, %d) = %v, %v; want %d", ua, ub, got, err, want)
			}
		case 6:
			got, err := core.Eval(progs["ShlI32"], []core.Value{{Word: uint64(int64(int32(a)))}, {Word: uint64(int64(shift))}})
			if shift < 0 {
				if !errors.Is(err, core.ErrNegativeShift) {
					t.Fatalf("ShlI32(%d, %d): got %v, %v; want ErrNegativeShift", int32(a), shift, got, err)
				}
				return
			}
			want := int32(a) << shift
			if err != nil || len(got) != 1 || int32(int64(got[0].Word)) != want {
				t.Fatalf("ShlI32(%d, %d) = %v, %v; want %d", int32(a), shift, got, err, want)
			}
		case 7:
			got, err := core.Eval(progs["ShrI32"], []core.Value{{Word: uint64(int64(int32(a)))}, {Word: uint64(int64(shift))}})
			if shift < 0 {
				if !errors.Is(err, core.ErrNegativeShift) {
					t.Fatalf("ShrI32(%d, %d): got %v, %v; want ErrNegativeShift", int32(a), shift, got, err)
				}
				return
			}
			want := int32(a) >> shift
			if err != nil || len(got) != 1 || int32(int64(got[0].Word)) != want {
				t.Fatalf("ShrI32(%d, %d) = %v, %v; want %d", int32(a), shift, got, err, want)
			}
		case 8:
			ua := uint64(a)
			got, err := core.Eval(progs["ShrU64"], []core.Value{{Word: ua}, {Word: uint64(int64(shift))}})
			if shift < 0 {
				if !errors.Is(err, core.ErrNegativeShift) {
					t.Fatalf("ShrU64(%d, %d): got %v, %v; want ErrNegativeShift", ua, shift, got, err)
				}
				return
			}
			want := ua >> shift
			if err != nil || len(got) != 1 || got[0].Word != want {
				t.Fatalf("ShrU64(%d, %d) = %v, %v; want %d", ua, shift, got, err, want)
			}
		case 9:
			got, err := core.Eval(progs["NarrowWiden"], []core.Value{{Word: uint64(a)}})
			want := int32(int16(uint8(a)))
			if err != nil || len(got) != 1 || int32(int64(got[0].Word)) != want {
				t.Fatalf("NarrowWiden(%d) = %v, %v; want %d", a, got, err, want)
			}
		}
	})
}

// FuzzLoadValidateRender generates small valid Go functions across integer
// types, operators, slice operations and receiver updates and asserts that Load, Validate, and
// Render never panic.
func FuzzLoadValidateRender(f *testing.F) {
	f.Add(uint8(0), uint8(0), uint8(0))
	f.Add(uint8(1), uint8(3), uint8(1))
	f.Add(uint8(2), uint8(5), uint8(2))
	f.Add(uint8(3), uint8(7), uint8(3))
	f.Add(uint8(4), uint8(9), uint8(0))
	f.Add(uint8(8), uint8(0), uint8(4))
	f.Add(uint8(7), uint8(3), uint8(4))
	f.Add(uint8(2), uint8(3), uint8(5))
	f.Add(uint8(8), uint8(0), uint8(5))
	f.Add(uint8(4), uint8(1), uint8(6))
	f.Add(uint8(7), uint8(0), uint8(7))

	intTypes := []string{"int8", "int16", "int32", "int64", "uint8", "uint16", "uint32", "uint64", "int", "uint", "uintptr"}
	binOps := []string{"+", "-", "*", "/", "%", "&", "|", "^", "&^"}

	f.Fuzz(func(t *testing.T, typeIdx, opIdx, shape uint8) {
		typ := intTypes[int(typeIdx)%len(intTypes)]
		op := binOps[int(opIdx)%len(binOps)]

		var src string
		selector := "Target"
		switch shape % 8 {
		case 0:
			src = fmt.Sprintf("package fuzzgen\nfunc Target(a, b %s) %s { return a %s b }\n", typ, typ, op)
		case 1:
			src = fmt.Sprintf("package fuzzgen\nfunc Target(a, b %s) (%s, bool) { if a < b { return a %s b, true }; return b, false }\n", typ, typ, op)
		case 2:
			src = fmt.Sprintf("package fuzzgen\nfunc Target(s []uint64, i int, d %s) uint64 { old := s[i]; s[i] = old + uint64(d); return old }\n", typ)
		case 3:
			src = fmt.Sprintf("package fuzzgen\nfunc Target(a %s, s int8) %s { return a >> s }\n", typ, typ)
		case 4:
			selector = "Cell.Target"
			src = fmt.Sprintf(`package fuzzgen
type Cell struct { N %[1]s }
func (c *Cell) Target(d %[1]s) (%[1]s, %[1]s) {
	old := c.N
	if old < d { c.N = old %[2]s d } else { c.N++ }
	return old, c.N
}
`, typ, op)
		case 5:
			src = fmt.Sprintf(`package fuzzgen
func Target(a, b %[1]s, n uint8) %[1]s {
	for i := uint8(0); i < n; i++ {
		for j := i; j > 0; j-- {
			if a == b { continue }
			a, b = b, a %[2]s b
		}
	}
	return a
}
`, typ, op)
		case 7:
			src = fmt.Sprintf(`package fuzzgen
type Cell struct{ N %[1]s }
func Target(a,b *Cell,d %[1]s) %[1]s {
 if a == nil || b == nil { return 0 }
 a.N = a.N %[2]s d
 b.N++
 return a.N
}
`, typ, op)
		case 6:
			src = fmt.Sprintf("package fuzzgen\nfunc Target(a [%d]%s, s []%s, i int) [%d]%s { a[i] = s[i]; return a }\n", opIdx, typ, typ, opIdx, typ)
		}

		dir := t.TempDir()
		if err := os.WriteFile(filepath.Join(dir, "go.mod"), []byte(testutil.GoMod("example.org/fuzzgen")), 0600); err != nil {
			t.Fatal(err)
		}
		if err := os.WriteFile(filepath.Join(dir, "target.go"), []byte(src), 0600); err != nil {
			t.Fatal(err)
		}

		p, err := core.Load(dir, ".", selector)
		if err != nil {
			return // Clean rejection is always valid.
		}
		if err := core.Validate(p); err != nil {
			t.Fatalf("Load returned invalid program for:\n%s\nerr: %v", src, err)
		}
		_, _ = core.Render(p, "auto")
	})
}
