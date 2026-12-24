package cache

import (
	"encoding/json"
	"fmt"
	"math"
	"strconv"
	"testing"
)

// row is one compiled call. A cache in Out lists max, used and conf.limit, the
// fields that differ between calls. Integers are in two's complement. A nil
// pointer is written as a zero struct, which is what the model returns for it.
type row struct {
	Name string
	Args []int64
	Out  [][]uint64
}

func state(c *Cache) []uint64 {
	if c == nil {
		c = new(Cache)
	}
	return []uint64{uint64(c.max), uint64(c.used), uint64(c.conf.limit)}
}

func number(n int64) []uint64 { return []uint64{uint64(n)} }

func flag(b bool) []uint64 {
	if b {
		return []uint64{1}
	}
	return []uint64{0}
}

func show(t *testing.T, name string, args []int64, out ...[]uint64) {
	data, err := json.Marshal(row{Name: name, Args: args, Out: out})
	if err != nil {
		t.Fatal(err)
	}
	fmt.Printf("cache/%d %s\n", strconv.IntSize, data)
}

// TestNativeCache prints compiled Go observations for the differential test in
// internal/core.
func TestNativeCache(t *testing.T) {
	values := []int64{math.MinInt64, -1, 0, 1, 7, 10, math.MaxInt64}
	for _, x := range values {
		c := New(x)
		if c.items == nil || c.onEvict == nil || c.wake == nil || c.sizer == nil || c.peer == nil || c.conf.tags == nil {
			t.Fatal("New left a field unset")
		}
		show(t, "New", []int64{x}, state(c))
		c, err := Open(x)
		show(t, "Open", []int64{x}, state(c), flag(err != nil))
		a, b := Apart(x)
		show(t, "Apart", []int64{x}, number(a), number(b))
		for _, n := range values {
			used, ok := Reset(x, n)
			show(t, "Reset", []int64{x, n}, number(used), flag(ok))
			show(t, "Local", []int64{x, n}, flag(Local(x, n)))
			for _, m := range []int64{-1, 1, 6, math.MaxInt64} {
				show(t, "Fits", []int64{x, n, m}, flag(Fits(x, n, m)))
			}
		}
	}
}

// TestShared shows why the model rejects a map that something else holds too.
func TestShared(t *testing.T) {
	a, b := Shared()
	a.items["x"] = 1
	if b.items["x"] != 1 {
		t.Fatal("expected one map")
	}
}
