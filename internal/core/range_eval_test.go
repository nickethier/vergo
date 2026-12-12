package core_test

import (
	"errors"
	"math"
	"slices"
	"testing"

	"github.com/nickethier/vergo/internal/core"
)

func TestReverseRangeOrderedEval(t *testing.T) {
	inputs := append(sliceCorpus(), []uint64{0, math.MaxUint64, 3, 1, 8, 5, 2})
	for _, target := range []struct {
		arch string
		bits int
	}{{"amd64", 64}, {"386", 32}} {
		t.Run(target.arch, func(t *testing.T) {
			t.Setenv("GOARCH", target.arch)
			p, err := core.Load(".", "slices", "reverseRangeOrdered")
			if err != nil {
				t.Fatal(err)
			}
			if p.Bits != target.bits || !p.Writable || len(p.Callees) != 0 ||
				!slices.Equal(p.Inputs, []string{"[]uint64", "int", "int"}) ||
				!slices.Equal(p.Results, []string{"[]uint64"}) ||
				!slices.Equal(p.Slots, []string{"int", "int", "[]uint64"}) {
				t.Fatalf("unexpected writable IR signature: %+v", p)
			}
			for _, input := range inputs {
				original := slices.Clone(input)
				for a := 0; a <= len(input); a++ {
					for b := a; b <= len(input); b++ {
						want := slices.Clone(original)
						slices.Reverse(want[a:b])
						got, err := core.Eval(p, []core.Value{{Slice: input}, {Word: uint64(a)}, {Word: uint64(b)}})
						if err != nil || len(got) != 1 || !slices.Equal(got[0].Slice, want) ||
							(got[0].Slice == nil) != (want == nil) {
							t.Fatalf("reverseRangeOrdered(%v, %d, %d) = %v, %v, want %v", original, a, b, got, err, want)
						}
						if len(got[0].Slice) > 0 {
							got[0].Slice[0]++
						}
						if !slices.Equal(input, original) {
							t.Fatalf("input mutated for [%d:%d]: got %v, want %v", a, b, input, original)
						}
					}
				}
			}
			_, err = core.Eval(p, []core.Value{{Slice: []uint64{0, 1}}, {Word: math.MaxUint64}, {Word: 2}})
			if !errors.Is(err, core.ErrInvalid) {
				t.Fatalf("negative lower bound: got %v, want %v", err, core.ErrInvalid)
			}
		})
	}
}
