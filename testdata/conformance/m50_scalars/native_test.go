package order

import (
	"encoding/json"
	"fmt"
	"math"
	"strconv"
	"testing"
)

type row struct {
	Name  string
	In    []int64
	Out   []int64
	Panic bool
}

func word(b bool) int64 {
	if b {
		return 1
	}
	return 0
}

// TestNativeScalars prints compiled Go observations for the differential test
// in internal/core. A Boolean is 0 or 1, and so is err != nil.
func TestNativeScalars(t *testing.T) {
	show := func(name string, call func() []int64, in ...int64) {
		r := row{Name: name, In: in}
		func() {
			defer func() { r.Panic = recover() != nil }()
			r.Out = call()
		}()
		data, err := json.Marshal(r)
		if err != nil {
			t.Fatal(err)
		}
		fmt.Printf("scalars/%d %s\n", strconv.IntSize, data)
	}
	for _, n := range []int{math.MinInt, -1, 0, 1, 2, 3, math.MaxInt} {
		s := State(n)
		show("State.CanEdit", func() []int64 { return []int64{word(s.CanEdit())} }, int64(n))
		show("State.Next", func() []int64 { return []int64{int64(s.Next())} }, int64(n))
		for _, tries := range []uint8{0, 2, 3, 255} {
			j := Job{s, tries}
			show("Job.Retry", func() []int64 { return []int64{word(j.Retry())} }, int64(n), int64(tries))
			show("Job.Advance", func() []int64 {
				moved := j.Advance()
				return []int64{word(moved), int64(j.State), int64(j.Tries)}
			}, int64(n), int64(tries))
		}
	}
	for _, l := range []uint8{0, 1, 9, 10, 11, 255} {
		for _, n := range []uint8{0, 1, 9, 10, 245, 255} {
			show("Level.Raise", func() []int64 { return []int64{int64(Level(l).Raise(Level(n)))} }, int64(l), int64(n))
			if n > 10 {
				continue // Lean's decide cannot unroll that many visits.
			}
			show("Climb", func() []int64 { return []int64{int64(Climb(Level(l), n))} }, int64(l), int64(n))
		}
	}
	for _, c := range []int64{math.MinInt64, -7, 0, 7, math.MaxInt64} {
		for _, n := range []int64{math.MinInt64, -1, 0, 1, 2, math.MaxInt64} {
			show("Cents.Share", func() []int64 {
				share, err := Cents(c).Share(n)
				return []int64{int64(share), word(err != nil)}
			}, c, n)
			show("Cents.Per", func() []int64 { return []int64{int64(Cents(c).Per(n))} }, c, n)
		}
	}
	for i := range int64(4) {
		a, owner := i&1 == 1, i&2 == 2
		show("Access.Or", func() []int64 { return []int64{word(bool(Access(a).Or(owner)))} }, word(a), word(owner))
	}
}
