package partial

import (
	"encoding/json"
	"fmt"
	"math"
	"strconv"
	"testing"
)

// row is one compiled call. In lists the modeled fields of the structs and then
// the other arguments.
type row struct {
	Name    string
	In, Out []uint64
}

func flag(b bool) uint64 {
	if b {
		return 1
	}
	return 0
}

// fillings differ only in the fields that have no model.
func fillings(max, used uint64) []Limiter {
	return []Limiter{
		{max: max, used: used},
		{max: max, used: used, names: map[string]uint64{"a": max}, onFull: func() { panic("called") }, last: &used},
	}
}

// TestNativePartial prints compiled Go observations for the differential test
// in internal/core.
func TestNativePartial(t *testing.T) {
	seen := map[string]string{}
	show := func(name string, in, out []uint64) {
		data, err := json.Marshal(row{name, in, out})
		if err != nil {
			t.Fatal(err)
		}
		// The fields without a model must not change the result.
		key, got := fmt.Sprint(name, in), fmt.Sprint(out)
		if old, ok := seen[key]; ok {
			if old != got {
				t.Fatalf("%s: %s and %s", key, old, got)
			}
			return
		}
		seen[key] = got
		fmt.Printf("partial/%d %s\n", strconv.IntSize, data)
	}
	amounts := []uint64{0, 1, 4, 5, math.MaxUint64}
	limits := [][2]uint64{{0, 0}, {10, 2}, {3, 9}, {math.MaxUint64, 1}}
	for _, x := range limits {
		for _, l := range fillings(x[0], x[1]) {
			show("Spare", x[:], []uint64{Spare(l)})
			for _, n := range amounts {
				taken, ok := Twice(l, n)
				show("Twice", []uint64{x[0], x[1], n}, []uint64{taken, flag(ok)})
				show("Zero", []uint64{x[0], x[1], n}, []uint64{flag(Zero(l, n))})
				show("Keeps", []uint64{x[0], x[1], n}, []uint64{flag(Keeps(x[0], x[1], n))})
				for _, y := range limits {
					for _, m := range fillings(y[0], y[1]) {
						p := Pool{spare: l, main: m, wake: make(chan struct{}, 1)}
						show("Share", []uint64{x[0], x[1], y[0], y[1], n}, []uint64{Share(p, n)})
					}
				}
			}
		}
	}
}
