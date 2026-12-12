package core_test

import (
	"fmt"
	"math"
	"os/exec"
	"slices"
	"strings"
	"testing"

	"github.com/nickethier/vergo/internal/check"
	"github.com/nickethier/vergo/internal/core"
)

type partialInsertionCase struct {
	Xs   []uint64
	A, B int
}

type partialInsertionResult struct {
	Success bool
	Xs      []uint64
}

func TestPartialInsertionOrderedNativeReplay(t *testing.T) {
	const helper = "partialInsertionSortOrdered"
	ascending := func(width int, prefix uint64) []uint64 {
		xs := make([]uint64, width+2)
		xs[0], xs[width+1] = prefix, 99
		for i := 1; i <= width; i++ {
			xs[i] = uint64(i)
		}
		return xs
	}
	window := func(xs []uint64) partialInsertionCase {
		return partialInsertionCase{xs, 1, len(xs) - 1}
	}
	budget := func(width, inversions int) partialInsertionCase {
		xs := ascending(width, 0)
		for i := 0; i < inversions; i++ {
			j := 1 + 3*i
			xs[j], xs[j+1] = xs[j+1], xs[j]
		}
		return window(xs)
	}
	frame := func(prefix uint64) partialInsertionCase {
		xs := ascending(50, prefix)
		xs[1], xs[2], xs[3] = 2, 3, 1
		return window(xs)
	}
	bothShifts := ascending(50, 0)
	bothShifts[1], bothShifts[2], bothShifts[3] = 2, 3, 9
	copy(bothShifts[4:10], []uint64{1, 4, 5, 6, 7, 8})
	frameCounterexample := ascending(50, 0)
	frameCounterexample[0], frameCounterexample[1], frameCounterexample[2], frameCounterexample[3] = 1, 9, 2, 3
	// The sixth adjacent inversion is the only one left after five repairs.
	sixth := ascending(50, 0)
	sixth[16], sixth[17] = sixth[17], sixth[16]
	selected := []struct {
		name string
		in   partialInsertionCase
		want partialInsertionResult
		lean bool
	}{
		{"empty offset window", partialInsertionCase{[]uint64{9, 8}, 1, 1}, partialInsertionResult{false, []uint64{9, 8}}, true},
		{"singleton", partialInsertionCase{[]uint64{9, 8, 7}, 1, 2}, partialInsertionResult{true, []uint64{9, 8, 7}}, true},
		{"unsigned sorted window", partialInsertionCase{[]uint64{9, 0, 1 << 63, math.MaxUint64, 8}, 1, 4}, partialInsertionResult{true, []uint64{9, 0, 1 << 63, math.MaxUint64, 8}}, true},
		{"repair disallowed at length 49", budget(49, 1), partialInsertionResult{false, budget(49, 1).Xs}, true},
		{"left and right shifts", window(bothShifts), partialInsertionResult{true, ascending(50, 0)}, true},
		{"bounded predecessor", frame(0), partialInsertionResult{true, ascending(50, 0)}, true},
		{"unbounded predecessor", frame(9), partialInsertionResult{true, frameCounterexample}, true},
		{"four repairs", budget(50, 4), partialInsertionResult{true, ascending(50, 0)}, false},
		{"fifth repair leaves sorted data", budget(50, 5), partialInsertionResult{false, ascending(50, 0)}, true},
		{"sixth repair exceeds budget", budget(50, 6), partialInsertionResult{false, sixth}, false},
	}
	var cases []partialInsertionCase
	for _, tc := range selected {
		cases = append(cases, tc.in)
	}
	for _, xs := range sliceCorpus() {
		for a := 0; a <= len(xs); a++ {
			for b := a; b <= len(xs); b++ {
				cases = append(cases, partialInsertionCase{xs, a, b})
			}
		}
	}
	wideLeft, wideRight := ascending(128, 0), ascending(128, 0)
	copy(wideLeft[1:128], wideLeft[2:129])
	wideLeft[128] = 1
	copy(wideRight[2:129], wideRight[1:128])
	wideRight[1] = math.MaxUint64
	descending, alternating := ascending(128, 0), ascending(128, 0)
	slices.Reverse(descending[1:129])
	for i := 1; i <= 128; i++ {
		alternating[i] = math.MaxUint64 * uint64(i%2)
	}
	for _, xs := range [][]uint64{wideLeft, wideRight, descending, alternating} {
		cases = append(cases, window(xs))
	}

	native := nativePartialInsertion(t, cases)
	var replay strings.Builder
	for i, tc := range selected {
		got := native[i]
		if got.Success != tc.want.Success || !slices.Equal(got.Xs, tc.want.Xs) {
			t.Fatalf("%s: native helper returned %+v, want %+v", tc.name, got, tc.want)
		}
		if tc.lean {
			fmt.Fprintf(&replay, "example : implementation %s %d %d = some (%t, %s) := by decide\n",
				insertionList(tc.in.Xs), tc.in.A, tc.in.B, got.Success, insertionList(got.Xs))
		}
	}
	t.Setenv("GOOS", "linux")
	for _, target := range []struct {
		arch string
		bits int
	}{{"386", 32}, {"amd64", 64}} {
		t.Run(target.arch, func(t *testing.T) {
			t.Setenv("GOARCH", target.arch)
			p := evalLoad(t, ".", "slices", helper)
			if p.Bits != target.bits || !p.Writable || !slices.Equal(p.Inputs, []string{"[]uint64", "int", "int"}) ||
				!slices.Equal(p.Results, []string{"bool", "[]uint64"}) {
				t.Fatalf("unexpected IR signature: %v -> %v (%d-bit, writable %t)", p.Inputs, p.Results, p.Bits, p.Writable)
			}
			for i, tc := range cases {
				original := slices.Clone(tc.Xs)
				got, err := core.Eval(p, []core.Value{{Slice: tc.Xs}, {Word: uint64(tc.A)}, {Word: uint64(tc.B)}})
				want := native[i]
				if err != nil || len(got) != 2 || got[0].Word != bitWord(want.Success) || !slices.Equal(got[1].Slice, want.Xs) {
					t.Fatalf("%v [%d,%d): IR returned %v, %v, native %+v", original, tc.A, tc.B, got, err, want)
				}
				if !slices.Equal(tc.Xs, original) {
					t.Fatalf("IR modified its input: got %v, want %v", tc.Xs, original)
				}
			}
			t.Run("Lean", func(t *testing.T) {
				if _, err := exec.LookPath("lean"); err != nil {
					t.Skip("Lean required")
				}
				model, err := core.Render(p, "partial-insertion")
				if err != nil {
					t.Fatal(err)
				}
				const audit = "\ntheorem checked : Agreement := validated\n#print axioms checked\n"
				if _, out, err := check.Run(model + "\n" + replay.String() + audit); err != nil {
					t.Fatalf("agreement or native replay failed: %v\n%.4000s", err, out)
				}
				checkPartialInsertionMutation(t, model, audit)
			})
		})
	}
}

func nativePartialInsertion(t *testing.T, cases []partialInsertionCase) []partialInsertionResult {
	t.Helper()
	const bridge = `package slices
func VergoPartialInsertion(xs []uint64, a, b int) bool {
	return partialInsertionSortOrdered(xs, a, b)
}
`
	const runner = `package main
import (
	"encoding/json"
	"os"
	"slices"
)
func main() {
	var cases []struct { Xs []uint64; A, B int }
	if err := json.NewDecoder(os.Stdin).Decode(&cases); err != nil {
		panic(err)
	}
	results := make([]struct { Success bool; Xs []uint64 }, len(cases))
	for i, tc := range cases {
		results[i].Success = slices.VergoPartialInsertion(tc.Xs, tc.A, tc.B)
		results[i].Xs = tc.Xs
	}
	if err := json.NewEncoder(os.Stdout).Encode(results); err != nil {
		panic(err)
	}
}
`
	return replayNativeSliceHelper[partialInsertionResult](t, "partialInsertionSortOrdered", bridge, runner, cases)
}

func checkPartialInsertionMutation(t *testing.T, model, audit string) {
	t.Helper()
	const before = "(.done true "
	const after = "(.done false "
	cut := strings.LastIndex(model, "\n-- Agreement certificate")
	if cut < 0 || !strings.Contains(model[:cut], before) {
		t.Fatal("expected an executable return with the success flag set")
	}
	mutant := strings.ReplaceAll(model[:cut], before, after)
	const probe = `
example : implementation [9, 8, 7] 1 2 = some (false, [9, 8, 7]) := by decide
theorem checked : True := trivial
#print axioms checked
`
	if _, out, err := check.Run(mutant + probe); err != nil {
		t.Fatalf("mutant failed to type-check or return the changed flag: %v\n%.2000s", err, out)
	}
	if _, out, err := check.Run(mutant + model[cut:] + audit); err == nil ||
		!strings.Contains(out, "error: tactic 'rfl' failed") {
		t.Fatalf("expected Lean to reject the changed flag against the fixed quote: %v\n%.2000s", err, out)
	}
}
