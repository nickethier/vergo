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

func TestHeapSortNativeReplay(t *testing.T) {
	type input struct {
		Xs     []uint64
		Lo, Hi int
	}
	cases := []input{
		{nil, 0, 0}, {[]uint64{8, 9}, 1, 1}, {[]uint64{1}, 0, 1}, {[]uint64{2, 1}, 0, 2},
		{[]uint64{3, 1, 3, 1}, 0, 4}, {[]uint64{5, 4, 3, 2, 1}, 0, 5}, {[]uint64{1, 2, 3, 4, 5}, 0, 5},
		{[]uint64{99, math.MaxUint64, 2, 0, 1 << 63, 88}, 1, 5},
	}
	t.Setenv("GOOS", "linux")
	for _, arch := range []string{"386", "amd64"} {
		t.Run(arch, func(t *testing.T) {
			t.Setenv("GOARCH", arch)
			p := evalLoad(t, ".", "slices", "heapSortOrdered")
			restored, automatic := replayModel(t, p)
			limit := uint64(1) << (p.Bits - 1)
			// The final native case wraps and exits before any access. The
			// mathematical index adapter must still reject this input.
			inputs := append(slices.Clone(cases), input{nil, int(-limit), int(limit - 1)})
			native := replayNativeSliceHelperOn[[]uint64](t, "linux", arch, "heapSortOrdered", `package slices
func VergoHeapSort(xs []uint64, lo, hi int) { heapSortOrdered(xs, lo, hi) }
`, `package main
import ("encoding/json"; "os"; "slices")
func main() {
 var cases []struct { Xs []uint64; Lo, Hi int }
 if err := json.NewDecoder(os.Stdin).Decode(&cases); err != nil { panic(err) }
 results := make([][]uint64, len(cases))
 for i, tc := range cases { slices.VergoHeapSort(tc.Xs, tc.Lo, tc.Hi); results[i] = tc.Xs }
 if err := json.NewEncoder(os.Stdout).Encode(results); err != nil { panic(err) }
}
`, inputs)
			var replay, autoReplay strings.Builder
			for i, tc := range inputs {
				original := slices.Clone(tc.Xs)
				for _, q := range []*core.Program{p, restored} {
					got, err := core.Eval(q, []core.Value{{Slice: tc.Xs}, {Word: uint64(tc.Lo)}, {Word: uint64(tc.Hi)}})
					if err != nil || len(got) != 1 || !slices.Equal(got[0].Slice, native[i]) || !slices.Equal(tc.Xs, original) {
						t.Fatalf("%+v: IR %v, %v; native %v", tc, got, err, native[i])
					}
				}
				if i == len(cases) {
					args := fmt.Sprintf("[] (%d) (%d)", tc.Lo, tc.Hi)
					oracleExample(&autoReplay, args, "some []")
					oracleExample(&replay, args, "none")
					continue
				}
				fmt.Fprintf(&replay, "example : implementation %s %d %d = some %s := by decide\n", insertionList(tc.Xs), tc.Lo, tc.Hi, insertionList(native[i]))
			}
			// The heap-build call reaches an out-of-bounds child before any pop.
			checkEval(t, p, []core.Value{{Slice: []uint64{1}}, {Word: 2}, {Word: 4}}, core.ErrInvalid)
			replay.WriteString("example : implementation [1] 2 4 = none := by decide\n")
			checkOracleLean(t, automatic, autoReplay.String())
			model, err := core.Render(p, "heap-sort")
			if err != nil {
				t.Fatal(err)
			}
			const audit = "\ntheorem checked : Agreement := validated\n#print axioms checked\n"
			if _, err := exec.LookPath("lean"); err != nil {
				t.Skip("Lean required for agreement replay")
			}
			if _, out, err := check.Run(model + "\n" + replay.String() + audit); err != nil {
				t.Fatalf("replay: %v\n%s", err, out)
			}
			cut := strings.LastIndex(model, "\n-- Agreement certificate")
			executable, quote := model[:cut], model[cut:]
			mutant := strings.ReplaceAll(executable, "Int.tdiv", "Int.ediv")
			if mutant == executable {
				t.Fatal("missing signed division")
			}
			if _, out, err := check.Run(mutant + quote + audit); err == nil || !strings.Contains(out, "error: tactic 'rfl' failed") {
				t.Fatalf("changed division agreed with fixed quotation: %v\n%s", err, out)
			}
		})
	}
}
