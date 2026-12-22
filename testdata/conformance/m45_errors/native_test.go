package failing

import (
	"encoding/json"
	"fmt"
	"math"
	"strconv"
	"testing"
)

type row struct {
	Name   string
	Args   []int64
	Slice  []uint64
	Value  int64
	Failed bool // The Boolean result for Allowed.
}

// TestNativeErrors prints compiled Go observations for the differential
// test in internal/core. Only err != nil is recorded for an error.
func TestNativeErrors(t *testing.T) {
	show := func(r row) {
		data, err := json.Marshal(r)
		if err != nil {
			t.Fatal(err)
		}
		fmt.Printf("errors/%d %s\n", strconv.IntSize, data)
	}
	for _, a := range [][2]uint64{{0, 0}, {7, 0}, {0, 1}, {7, 2}, {math.MaxInt64, 1}, {1, math.MaxInt64}} {
		q, err := Divide(a[0], a[1])
		show(row{Name: "Divide", Args: []int64{int64(a[0]), int64(a[1])}, Value: int64(q), Failed: err != nil})
		err = Window{a[0], a[1]}.Validate()
		show(row{Name: "Window.Validate", Args: []int64{int64(a[0]), int64(a[1])}, Failed: err != nil})
	}
	for _, n := range []int{math.MinInt, -1, 0, 1, 99, 100, 101, math.MaxInt} {
		p, err := Percent(n)
		show(row{Name: "Allowed", Args: []int64{int64(n)}, Failed: Allowed(n)})
		show(row{Name: "Percent", Args: []int64{int64(n)}, Value: int64(p), Failed: err != nil})
	}
	for _, xs := range [][]uint64{nil, {}, {0}, {3}, {0, 1}, {1, 0}, {1, 2, 3}, {1, 2, 0}} {
		x, err := First(xs)
		show(row{Name: "First", Slice: xs, Value: int64(x), Failed: err != nil})
		show(row{Name: "Nonzero", Slice: xs, Failed: Nonzero(xs) != nil})
	}
	for _, a := range [][2]uint8{{0, 0}, {5, 0}, {5, 6}, {5, 5}, {5, 1}, {9, 4}} {
		n, err := Drain(a[0], a[1])
		show(row{Name: "Drain", Args: []int64{int64(a[0]), int64(a[1])}, Value: int64(n), Failed: err != nil})
	}
}
