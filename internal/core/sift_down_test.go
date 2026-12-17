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

func TestSiftDownNativeReplay(t *testing.T) {
	type input struct {
		Xs            []uint64
		Lo, Hi, First int
	}
	cases := []input{
		{[]uint64{9}, 0, 0, 1},
		{[]uint64{1}, 0, 1, 0},
		{[]uint64{9, 8}, 1, 1, 1},
		{[]uint64{1, 2}, 0, 2, 0},
		{[]uint64{1, 2, 2}, 0, 3, 0},
		{[]uint64{99, 88, 1, 4, 3, 8, 77}, 1, 5, 1},
		{[]uint64{0, 9, math.MaxUint64, 8, 7, 1 << 63, 6}, 0, 7, 0},
	}
	t.Setenv("GOOS", "linux")
	for _, arch := range []string{"386", "amd64"} {
		t.Run(arch, func(t *testing.T) {
			t.Setenv("GOARCH", arch)
			p := evalLoad(t, ".", "slices", "siftDownOrdered")
			restored, automatic := replayModel(t, p)
			limit := uint64(1) << (p.Bits - 1)
			// The final native case wraps and exits before any access. The
			// mathematical index adapter must still reject this input.
			inputs := append(slices.Clone(cases), input{nil, int(-(limit / 2) - 1), 0, 0})
			native := replayNativeSliceHelperOn[[]uint64](t, "linux", arch, "siftDownOrdered", `package slices
func VergoSiftDown(xs []uint64, lo, hi, first int) { siftDownOrdered(xs, lo, hi, first) }
`, `package main
import ("encoding/json"; "os"; "slices")
func main() {
 var cases []struct { Xs []uint64; Lo, Hi, First int }
 if err := json.NewDecoder(os.Stdin).Decode(&cases); err != nil { panic(err) }
 results := make([][]uint64, len(cases))
 for i, tc := range cases { slices.VergoSiftDown(tc.Xs, tc.Lo, tc.Hi, tc.First); results[i] = tc.Xs }
 if err := json.NewEncoder(os.Stdout).Encode(results); err != nil { panic(err) }
}
`, inputs)
			var replay, autoReplay strings.Builder
			for i, tc := range inputs {
				original := slices.Clone(tc.Xs)
				for _, q := range []*core.Program{p, restored} {
					got, err := core.Eval(q, []core.Value{{Slice: tc.Xs}, {Word: uint64(tc.Lo)}, {Word: uint64(tc.Hi)}, {Word: uint64(tc.First)}})
					if err != nil || len(got) != 1 || !slices.Equal(got[0].Slice, native[i]) || !slices.Equal(tc.Xs, original) {
						t.Fatalf("%+v: IR %v, %v; native %v", tc, got, err, native[i])
					}
				}
				if i == len(cases) {
					args := fmt.Sprintf("[] (%d) 0 0", tc.Lo)
					oracleExample(&autoReplay, args, "some []")
					oracleExample(&replay, args, "none")
					continue
				}
				fmt.Fprintf(&replay, "example : implementation %s %d %d %d = some %s := by decide\n", insertionList(tc.Xs), tc.Lo, tc.Hi, tc.First, insertionList(native[i]))
			}
			// Positive overflow wraps to a negative child and faults on access.
			for _, q := range []*core.Program{p, restored} {
				out, err := core.Execute(q, []core.Value{{}, {Word: limit / 2}, {}, {}})
				if err != nil || out.Status != core.Panicked || out.Cause != core.ErrBounds {
					t.Fatalf("wrapped child: %+v %v", out, err)
				}
			}
			args := fmt.Sprintf("[] %d 0 0", limit/2)
			oracleExample(&autoReplay, args, "none")
			oracleExample(&replay, args, "none")
			checkOracleLean(t, automatic, autoReplay.String())
			if _, err := exec.LookPath("lean"); err != nil {
				t.Skip("Lean required")
			}
			model, err := core.Render(p, "sift-down")
			if err != nil {
				t.Fatal(err)
			}
			const audit = "\ntheorem checked : Agreement := validated\n#print axioms checked\n"
			if _, out, err := check.Run(model + "\n" + replay.String() + audit); err != nil {
				t.Fatalf("replay: %v\n%s", err, out)
			}
			cut := strings.LastIndex(model, "\n-- Agreement certificate")
			if cut < 0 {
				t.Fatal("missing quotation")
			}
			executable, quote := model[:cut], model[cut:]
			mutant := strings.ReplaceAll(executable, "(2 *", "(3 *")
			if mutant == executable {
				t.Fatal("missing executable doubling or quotation")
			}
			const probe = "\ntheorem checked : implementation [0, 1, 4, 7, 5] 1 5 0 = some [0, 5, 4, 7, 1] := by decide\n#print axioms checked\n"
			if _, out, err := check.Run(mutant + probe); err != nil {
				t.Fatalf("mutant did not compute the predicted wrong result: %v\n%s", err, out)
			}
			if _, out, err := check.Run(mutant + quote + audit); err == nil || !strings.Contains(out, "error: tactic 'rfl' failed") {
				t.Fatalf("changed doubling agreed with unchanged quotation: %v\n%s", err, out)
			}
		})
	}
}
