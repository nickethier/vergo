package scan_test

import (
	"context"
	"errors"
	"fmt"
	"math"
	"os"
	"os/exec"
	"path/filepath"
	"slices"
	"strconv"
	"strings"
	"testing"
	"time"

	"github.com/nickethier/vergo/internal/scan"
)

type input struct {
	xs, ys []uint64
	key    uint64
}

func probes() []input {
	backing := []uint64{2, 2, 2, 1, 2}
	return []input{
		{nil, []uint64{}, 0},
		{[]uint64{}, nil, 1},
		{[]uint64{1}, nil, 0},
		{[]uint64{1}, []uint64{1}, 1},
		{[]uint64{1, 3, 3, 9}, []uint64{1, 3, 3, 8}, 3},
		{[]uint64{1, 3, 3, 9}, []uint64{1, 3, 3, 9}, 7},
		{[]uint64{9, 2, 5, 1}, []uint64{9, 2}, 4},
		{[]uint64{0, 1 << 63, math.MaxUint64}, []uint64{0, 1 << 63, math.MaxUint64}, math.MaxUint64},
		{[]uint64{0, 1 << 63, math.MaxUint64}, []uint64{math.MaxUint64, 1 << 63, 0}, 1 << 63},
		{[]uint64{math.MaxUint64}, []uint64{0}, math.MaxUint64},
		{backing[:2], backing[1:3], 2},
		{backing[:3], backing[1:4], 1},
		{backing, backing, 1},
	}
}

// Only the stdlib's explicit empty-input panic is a valid panic oracle.
// A bounds fault or panic on nonempty data must fail the test.
func native(name string, in input) (word uint64, err error) {
	var b bool
	switch name {
	case "Equal":
		b = slices.Equal(in.xs, in.ys)
	case "Index":
		return uint64(slices.Index(in.xs, in.key)), nil
	case "Contains":
		b = slices.Contains(in.xs, in.key)
	case "Min", "Max":
		defer func() {
			if p := recover(); p != nil {
				if len(in.xs) != 0 || p != "slices."+name+": empty list" {
					panic(p)
				}
				err = scan.ErrPanic
			}
		}()
		if name == "Max" {
			return slices.Max(in.xs), nil
		}
		return slices.Min(in.xs), nil
	default:
		panic(name)
	}
	if b {
		return 1, nil
	}
	return 0, nil
}

func load(t *testing.T, name string) *scan.Program {
	t.Helper()
	p, err := scan.Load(".", "slices", name)
	if err != nil {
		t.Fatal(err)
	}
	return p
}

// Enumerate every slice of length 0 through 4 over three values, retaining
// duplicates, nonmonotone inputs, and both extremes of uint64.
func corpus() [][]uint64 {
	var out [][]uint64
	var visit func([]uint64)
	visit = func(xs []uint64) {
		out = append(out, slices.Clone(xs))
		if len(xs) < 4 {
			for _, v := range []uint64{0, 1, math.MaxUint64} {
				visit(append(xs, v))
			}
		}
	}
	visit(nil)
	return out
}

var targets = []string{"Equal", "Index", "Contains", "Min", "Max"}

func TestScanDifferential(t *testing.T) {
	all := corpus()
	for _, name := range targets {
		t.Run(name, func(t *testing.T) {
			p := load(t, name)
			count := 0
			check := func(in input) {
				count++
				want, nativeErr := native(name, in)
				got, err := scan.Eval(p, in.xs, in.ys, in.key)
				if !errors.Is(err, nativeErr) || got != want {
					t.Fatalf("%+v: IR (%d, %v), native (%d, %v)", in, got, err, want, nativeErr)
				}
			}
			for _, in := range probes() {
				check(in)
			}
			for _, xs := range all {
				switch name {
				case "Equal":
					for _, ys := range all {
						check(input{xs: xs, ys: ys})
					}
				case "Index", "Contains":
					for _, k := range []uint64{0, 1, 2, 1 << 63, math.MaxUint64} {
						check(input{xs: xs, key: k})
					}
				default:
					check(input{xs: xs})
				}
			}
			t.Logf("%d native observations", count)
		})
	}
}

func list(xs []uint64) string {
	return strings.ReplaceAll(fmt.Sprint(xs), " ", ", ")
}

func TestScanLeanDifferential(t *testing.T) {
	bin, err := exec.LookPath("lean")
	if err != nil {
		t.Skip("Lean required")
	}
	for _, name := range targets {
		t.Run(name, func(t *testing.T) {
			p := load(t, name)
			model, _, err := scan.Render(p)
			if err != nil {
				t.Fatal(err)
			}
			if p.Callee != nil {
				child, _, err := scan.Render(p.Callee)
				if err != nil {
					t.Fatal(err)
				}
				model = "import Std\nnamespace Child\n" + strings.TrimPrefix(child, "import Std") + "\nend Child\n" + strings.TrimPrefix(model, "import Std")
			}
			var source strings.Builder
			source.WriteString(model + "\n")
			for _, in := range probes() {
				word, err := native(name, in)
				value := strconv.FormatUint(word, 10)
				if p.Result == "int" {
					value = strconv.FormatInt(int64(word), 10)
				}
				rhs := ".done (" + value + ")"
				if errors.Is(err, scan.ErrPanic) {
					rhs = ".panic"
				} else if err != nil {
					t.Fatal(err)
				}
				fmt.Fprintf(&source, "example : implementation %s %s %d = %s := by decide\n", list(in.xs), list(in.ys), in.key, rhs)
			}
			path := filepath.Join(t.TempDir(), name+".lean")
			if err := os.WriteFile(path, []byte(source.String()), 0600); err != nil {
				t.Fatal(err)
			}
			ctx, cancel := context.WithTimeout(t.Context(), 30*time.Second)
			defer cancel()
			if out, err := exec.CommandContext(ctx, bin, path).CombinedOutput(); err != nil {
				t.Fatalf("Lean: %v\n%s", err, out)
			}
		})
	}
}

// Keep unsuccessful calls distinct from a successful miss (-1). In
// particular, a failed callee cannot make Contains return false.
func TestCallFailures(t *testing.T) {
	p := load(t, "Contains")
	i := &scan.Expr{Kind: "i", Type: "int"}
	literal := func(s string) *scan.Expr { return &scan.Expr{Kind: "const", Type: "int", Value: s} }
	for _, tc := range []struct {
		name string
		step *scan.Node
		want error
	}{
		{"panic", &scan.Node{Kind: "panic"}, scan.ErrPanic},
		{"stalled", &scan.Node{Kind: "next", I: i}, scan.ErrFuel},
		{"badRead", &scan.Node{Kind: "next", I: i, Acc: &scan.Expr{Kind: "read", Type: "uint64", X: i}}, scan.ErrInvalid},
		{"overflow", &scan.Node{Kind: "next", I: &scan.Expr{Kind: "+", Type: "int", X: literal("2147483647"), Y: literal("1")}}, scan.ErrInvalid},
	} {
		t.Run(tc.name, func(t *testing.T) {
			p.Bits, p.Callee.Bits = 32, 32
			p.Callee.Step = tc.step
			if _, err := scan.Eval(p, nil, nil, 0); !errors.Is(err, tc.want) {
				t.Fatalf("got %v, want %v", err, tc.want)
			}
		})
	}
}
