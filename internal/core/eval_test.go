package core_test

import (
	"cmp"
	"errors"
	"math"
	"math/bits"
	"os"
	"path/filepath"
	"slices"
	"testing"

	"github.com/nickethier/vergo/internal/core"
	"github.com/nickethier/vergo/internal/testutil"
)

func bitWord(b bool) uint64 {
	if b {
		return 1
	}
	return 0
}

func checkEval(t *testing.T, p *core.Program, args []core.Value, wantErr error, want ...uint64) {
	t.Helper()
	got, err := core.Eval(p, args)
	if !errors.Is(err, wantErr) || len(got) != len(want) {
		t.Fatalf("%s.%s%v: got (%v,%v), want (%v,%v)", p.Package, p.Function, args, got, err, want, wantErr)
	}
	for i, v := range got {
		if v.Word != want[i] || v.Slice != nil {
			t.Fatalf("%s.%s%v: got %v, want %v", p.Package, p.Function, args, got, want)
		}
	}
}

func evalLoad(t *testing.T, dir, pkg, name string) *core.Program {
	t.Helper()
	p, err := core.Load(dir, pkg, name)
	if err != nil {
		t.Fatalf("loading %s.%s: %v", pkg, name, err)
	}
	return p
}

// For both input widths the native oracle runs on the host. The chosen
// observations have identical language-level results at either width.
func TestCoreStdlib(t *testing.T) {
	t.Setenv("GOOS", "linux")
	for arch, width := range map[string]int{"amd64": 64, "386": 32} {
		t.Run(arch, func(t *testing.T) {
			t.Setenv("GOARCH", arch)
			load := func(pkg, name string) *core.Program {
				t.Helper()
				p := evalLoad(t, ".", pkg, name)
				if p.Bits != width {
					t.Fatalf("%s.%s: expected target width %d, got %d", pkg, name, width, p.Bits)
				}
				return p
			}
			less, compare, add := load("cmp", "Less"), load("cmp", "Compare"), load("math/bits", "Add64")
			words := []uint64{0, 1, 2, 1<<63 - 1, 1 << 63, 1<<63 + 1, math.MaxUint64 - 1, math.MaxUint64}
			for _, x := range words {
				for _, y := range words {
					args := []core.Value{{Word: x}, {Word: y}}
					checkEval(t, less, args, nil, bitWord(cmp.Less(x, y)))
					checkEval(t, compare, args, nil, uint64(cmp.Compare(x, y)))
					for _, carry := range []uint64{0, 1} {
						sum, out := bits.Add64(x, y, carry)
						checkEval(t, add, append(args, core.Value{Word: carry}), nil, sum, out)
					}
				}
			}
			eq, lex := load("slices", "Equal"), load("slices", "Compare")
			index, contains := load("slices", "Index"), load("slices", "Contains")
			low, high := load("slices", "Min"), load("slices", "Max")
			sorted, search := load("slices", "IsSorted"), load("slices", "BinarySearch")
			checkPair := func(xs, ys []uint64) {
				args := []core.Value{{Slice: xs}, {Slice: ys}}
				checkEval(t, eq, args, nil, bitWord(slices.Equal(xs, ys)))
				checkEval(t, lex, args, nil, uint64(slices.Compare(xs, ys)))
			}
			checkKey := func(xs []uint64, k uint64) {
				args := []core.Value{{Slice: xs}, {Word: k}}
				checkEval(t, index, args, nil, uint64(slices.Index(xs, k)))
				checkEval(t, contains, args, nil, bitWord(slices.Contains(xs, k)))
				if slices.IsSorted(xs) {
					i, found := slices.BinarySearch(xs, k)
					checkEval(t, search, args, nil, uint64(i), bitWord(found))
				}
			}
			checkSingle := func(xs []uint64) {
				args := []core.Value{{Slice: xs}}
				checkEval(t, sorted, args, nil, bitWord(slices.IsSorted(xs)))
				for _, p := range []*core.Program{low, high} {
					v, err := nativeExtreme(p.Function, xs)
					if err == nil {
						checkEval(t, p, args, nil, v)
					} else {
						checkEval(t, p, args, err)
					}
				}
			}
			all := sliceCorpus()
			for _, xs := range all {
				checkSingle(xs)
				for _, ys := range all {
					checkPair(xs, ys)
				}
				for _, k := range []uint64{0, 1, 2, 1 << 63, math.MaxUint64} {
					checkKey(xs, k)
				}
			}
			backing := []uint64{2, 2, 2, 1, 2}
			for _, c := range []struct {
				xs, ys []uint64
				k      uint64
			}{
				{nil, []uint64{}, 0}, {[]uint64{}, nil, 1},
				{[]uint64{1}, nil, 0}, {[]uint64{1}, []uint64{1}, 1},
				{[]uint64{1, 3, 3, 9}, []uint64{1, 3, 3, 8}, 3},
				{[]uint64{1, 3, 3, 9}, []uint64{1, 3, 3, 9}, 7},
				{[]uint64{9, 2, 5, 1}, []uint64{9, 2}, 4},
				{[]uint64{0, 1 << 63, math.MaxUint64}, []uint64{0, 1 << 63, math.MaxUint64}, math.MaxUint64},
				{[]uint64{0, 1 << 63, math.MaxUint64}, []uint64{math.MaxUint64, 1 << 63, 0}, 1 << 63},
				{[]uint64{math.MaxUint64}, []uint64{0}, math.MaxUint64},
				{backing[:2], backing[1:3], 2}, {backing[:3], backing[1:4], 1}, {backing, backing, 1},
			} {
				checkPair(c.xs, c.ys)
				checkKey(c.xs, c.k)
				checkSingle(c.xs)
			}
		})
	}
}

func nativeExtreme(name string, xs []uint64) (v uint64, err error) {
	defer func() {
		if p := recover(); p != nil {
			if len(xs) != 0 || p != "slices."+name+": empty list" {
				panic(p)
			}
			err = core.ErrPanic
		}
	}()
	if name == "Min" {
		return slices.Min(xs), nil
	}
	return slices.Max(xs), nil
}

// All 121 slices of length at most four over three values.
func sliceCorpus() [][]uint64 {
	var all [][]uint64
	var visit func([]uint64)
	visit = func(xs []uint64) {
		all = append(all, slices.Clone(xs))
		if len(xs) < 4 {
			for _, x := range []uint64{0, 1, math.MaxUint64} {
				visit(append(xs, x))
			}
		}
	}
	visit(nil)
	return all
}

func TestCoreBoundaries(t *testing.T) {
	dir := t.TempDir()
	t.Setenv("GOWORK", "off")
	t.Setenv("GOOS", "linux")
	const source = `package edges
 func Pivot(lo,hi int) int {return int(uint(lo+hi)>>1)}
 func Pair(x,y int)(int,uint){return x+y,uint(x+y)}
 func Guard(xs []uint64,k uint64) bool {return len(xs)>0&&xs[0]==k}
 func Read(xs []uint64,k uint64) uint64 {_=xs[len(xs)];return k}
 func Divide(x,y uint64) uint64 {_=x/y;return 0}
 func First(xs []uint64) uint64 {if len(xs)==0{panic("empty")};return xs[0]}
 func Caller(xs []uint64) bool {return First(xs)==1}
 func Fault(xs []uint64,x uint64) uint64 {_=Divide(x,0);return Read(xs,x)}
 func Stall(i uint8) uint8 {for i!=255{i+=2};return i}
 func Forward(i uint8) bool {return Stall(i)==255}
 func Signed(x,y int) (int,int) {return x/y,x%y}
 func Bool(b bool) bool {return !b}
 func Shift(x,s int) int {_=x<<s;return x>>1}
 `
	for path, body := range map[string]string{"go.mod": testutil.GoMod("edges"), "edges.go": source} {
		if err := os.WriteFile(filepath.Join(dir, path), []byte(body), 0600); err != nil {
			t.Fatal(err)
		}
	}
	for arch, width := range map[string]int{"amd64": 64, "386": 32} {
		t.Run(arch, func(t *testing.T) {
			t.Setenv("GOARCH", arch)
			load := func(name string) *core.Program { return evalLoad(t, dir, ".", name) }
			limit := uint64(1) << (width - 1)
			checkEval(t, load("Pivot"), []core.Value{{Word: limit - 3}, {Word: limit - 1}}, nil, limit-2)
			checkEval(t, load("Pair"), []core.Value{{Word: limit - 1}, {Word: 1}}, nil, -limit, limit)
			checkEval(t, load("Guard"), []core.Value{{}, {Word: 0}}, nil, 0)
			checkEval(t, load("Read"), []core.Value{{}, {Word: 3}}, core.ErrInvalid)
			checkEval(t, load("Divide"), []core.Value{{Word: 1}, {}}, core.ErrDivideByZero)
			checkEval(t, load("Fault"), []core.Value{{}, {}}, core.ErrDivideByZero)
			checkEval(t, load("Signed"), []core.Value{{Word: -limit}, {Word: math.MaxUint64}}, nil, -limit, 0)
			checkEval(t, load("Bool"), []core.Value{{Word: 2}}, core.ErrInvalid)
			shift := load("Shift")
			checkEval(t, shift, []core.Value{{Word: math.MaxUint64 - 2}, {Word: 1}}, nil, math.MaxUint64-1)
			checkEval(t, shift, []core.Value{{Word: 1}, {Word: math.MaxUint64}}, core.ErrInvalid)
			forward := load("Forward")
			checkEval(t, forward, []core.Value{{}}, core.ErrFuel)
			checkEval(t, forward, []core.Value{{Word: 1}}, nil, 1)
			checkEval(t, forward, []core.Value{{Word: 256}}, core.ErrInvalid)
			caller := load("Caller")
			checkEval(t, caller, []core.Value{{}}, core.ErrPanic)
			checkEval(t, caller, []core.Value{{Slice: []uint64{1}}}, nil, 1)
		})
	}
}
