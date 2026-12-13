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

func TestPdqSortNativeReplay(t *testing.T) {
	type input struct {
		Xs            []uint64
		Lo, Hi, Limit int
	}
	cases := []input{{nil, 0, 0, 1}, {[]uint64{99, math.MaxUint64, 0, 1 << 63, 88}, 1, 4, 2}}
	add := func(n, limit int, value func(int) uint64) {
		xs := make([]uint64, n+2)
		xs[n+1] = 777
		for i := 0; i < n; i++ {
			xs[i+1] = value(i)
		}
		cases = append(cases, input{xs, 1, n + 1, limit})
	}
	add(24, 0, func(i int) uint64 { return uint64(24 - i) }) // heap fallback
	add(56, 5, func(i int) uint64 { return uint64(56 - i) }) // ninther gives decreasing hint
	add(64, 5, func(i int) uint64 {
		if i == 14 || i == 15 {
			return uint64(i ^ 1)
		}
		return uint64(i)
	}) // local inversion
	add(64, 5, func(i int) uint64 {
		if i < 12 {
			return uint64(i ^ 1)
		}
		return uint64(i)
	}) // repair can mutate then fail
	add(45, 5, func(i int) uint64 { return uint64(i % 3) }) // duplicate partitions
	add(48, 4, func(i int) uint64 {
		if i == 12 || i == 24 || i == 36 {
			return 1
		}
		return uint64(i + 2)
	}) // deliberately small sampled pivot
	t.Setenv("GOOS", "linux")
	for _, arch := range []string{"386", "amd64"} {
		t.Run(arch, func(t *testing.T) {
			t.Setenv("GOARCH", arch)
			native := replayNativeSliceHelperOn[[]uint64](t, "linux", arch, "pdqsortOrdered", `package slices
func VergoPdqSort(xs []uint64, lo, hi, limit int) { pdqsortOrdered(xs, lo, hi, limit) }
`, `package main
import ("encoding/json"; "os"; "slices")
func main() {
 var cases []struct { Xs []uint64; Lo, Hi, Limit int }
 if err := json.NewDecoder(os.Stdin).Decode(&cases); err != nil { panic(err) }
 results := make([][]uint64, len(cases))
 for i, tc := range cases { slices.VergoPdqSort(tc.Xs, tc.Lo, tc.Hi, tc.Limit); results[i] = tc.Xs }
 if err := json.NewEncoder(os.Stdout).Encode(results); err != nil { panic(err) }
}
`, cases)
			p := evalLoad(t, ".", "slices", "pdqsortOrdered")
			var replay strings.Builder
			for i, tc := range cases {
				args := []core.Value{{Slice: tc.Xs}, {Word: uint64(tc.Lo)}, {Word: uint64(tc.Hi)}, {Word: uint64(tc.Limit)}}
				original := slices.Clone(tc.Xs)
				got, err := core.Eval(p, args)
				if err != nil || len(got) != 1 || !slices.Equal(got[0].Slice, native[i]) || !slices.Equal(original, tc.Xs) {
					t.Fatalf("case %d: IR %v, %v; native %v", i, got, err, native[i])
				}
				fmt.Fprintf(&replay, "example : implementation %s %d %d %d = some %s := by native_decide\n", insertionList(tc.Xs), tc.Lo, tc.Hi, tc.Limit, insertionList(native[i]))
			}
			checkEval(t, p, []core.Value{{Slice: []uint64{1}}, {Word: 0}, {Word: 2}, {Word: 0}}, core.ErrInvalid)
			if _, err := core.EvalFuel(p, []core.Value{{Slice: []uint64{1}}, {Word: 0}, {Word: 1}, {Word: 0}}, 0); err != core.ErrFuel {
				t.Fatalf("loop fuel: %v", err)
			}
			model, err := core.Render(p, "pdqsort")
			if err != nil {
				t.Fatal(err)
			}
			const audit = "\ntheorem checked : Agreement := validated\n#print axioms checked\n"
			replay.WriteString("example : implementation [1] 0 2 0 = none := by decide\nexample : runRec 0 [1] 0 1 0 = none := by decide\n")
			if _, err := exec.LookPath("lean"); err != nil {
				t.Skip("Lean required for agreement replay")
			}
			if _, out, err := check.Run(model + "\n" + replay.String() + audit); err != nil {
				t.Fatalf("%v\n%.4000s", err, out)
			}
			if arch == "amd64" {
				cut := strings.LastIndex(model, "\n-- Agreement certificate")
				executable := model[:cut]
				mutant := strings.Replace(executable, "≤ 12 then (Option.elim", "≤ 13 then (Option.elim", 1)
				if mutant == executable {
					t.Fatal("missing insertion threshold")
				}
				if _, out, err := check.Run(mutant + model[cut:] + audit); err == nil || !strings.Contains(out, "error: tactic 'rfl' failed") {
					t.Fatalf("threshold mutant: %v\n%.4000s", err, out)
				}
			}
		})
	}
}
