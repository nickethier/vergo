package mutable

import (
	"encoding/json"
	"fmt"
	"strconv"
	"testing"
)

type observation struct {
	Name          string
	A, B          uint64
	N             uint8
	Before, After [2][]uint64
	Panic         bool
}

func panics(f func()) (result bool) {
	defer func() { result = recover() != nil }()
	f()
	return false
}

func TestNativeMutable(t *testing.T) {
	emit := func(r observation) {
		data, err := json.Marshal(r)
		if err != nil {
			t.Fatal(err)
		}
		fmt.Printf("mutable/%d %s\n", strconv.IntSize, data)
	}
	max := ^uint64(0)
	counts := func(m map[bool]uint64) []uint64 {
		if m == nil {
			return []uint64{0, 0, 0, 0}
		}
		v, ok := m[true]
		var has uint64
		if ok {
			has = 1
		}
		return []uint64{1, m[false], has, v}
	}
	cell := func(c *Cell) []uint64 {
		if c == nil {
			return []uint64{0}
		}
		return []uint64{c.N}
	}
	for _, n := range []uint8{0, 1, 3} {
		for _, id := range [][2]uint64{{0, 0}, {0, 2}, {1, 0}, {1, 1}, {1, 2}} {
			a, b := id[0], id[1]
			cells := []*Cell{nil, {max}, {7}}
			r := observation{Name: "Advance", A: a, B: b, N: n}
			r.Before = [2][]uint64{cell(cells[a]), cell(cells[b])}
			r.Panic = panics(func() { Advance(cells[a], cells[b], n) })
			r.After = [2][]uint64{cell(cells[a]), cell(cells[b])}
			emit(r)
			maps := []map[bool]uint64{nil, {false: 5}, {false: 7, true: 0}}
			if b != 0 {
				maps[1][true] = max
			}
			r = observation{Name: "Cycle", A: a, B: b, N: n}
			r.Before = [2][]uint64{counts(maps[a]), counts(maps[b])}
			r.Panic = panics(func() { Cycle(maps[a], n) })
			r.After = [2][]uint64{counts(maps[a]), counts(maps[b])}
			emit(r)
		}
		for _, xs := range [][]uint64{nil, {max, 7}} {
			r := observation{Name: "Bump", N: n}
			r.Before[0] = append([]uint64(nil), xs...)
			r.Panic = panics(func() { Bump(xs, n) })
			r.After[0] = xs
			emit(r)
		}
	}
}
