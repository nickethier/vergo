package readers

import (
	"encoding/json"
	"fmt"
	"strconv"
	"testing"
)

// Match the M24 composition oracle's observation format.
func TestNativeComposition(t *testing.T) {
	type row struct {
		Name          string
		A, B          uint64
		Key, Enabled  bool
		Before, After [2][]uint64
		Seed, Result  uint64
		Bytes         []uint64
		Panic         bool
	}
	emit := func(x row) {
		data, err := json.Marshal(x)
		if err != nil {
			t.Fatal(err)
		}
		fmt.Printf("composition/%d %s\n", strconv.IntSize, data)
	}
	cell := func(c *Cell) []uint64 {
		if c == nil {
			return []uint64{0}
		}
		return []uint64{c.N}
	}
	counts := func(m map[bool]uint64) []uint64 {
		r := make([]uint64, 4)
		for i, k := range []bool{false, true} {
			if x, ok := m[k]; ok {
				r[2*i] = 1
				r[2*i+1] = x
			}
		}
		return r
	}
	for _, ids := range [][2]uint64{{0, 0}, {0, 1}, {1, 0}, {1, 1}, {1, 2}} {
		for _, enabled := range []bool{false, true} {
			a, b := ids[0], ids[1]
			cells := []*Cell{nil, {^uint64(0)}, {8}}
			r := row{Name: "Observe", A: a, B: b, Enabled: enabled}
			r.Before = [2][]uint64{cell(cells[a]), cell(cells[b])}
			if a == b && a != 0 {
				r.Before[1] = cell(cells[2])
			}
			r.Result = Observe(cells[a], cells[b], enabled)
			r.After = [2][]uint64{cell(cells[a]), cell(cells[b])}
			emit(r)
			for _, key := range []bool{false, true} {
				maps := []map[bool]uint64{nil, {false: 0}, {true: 8}}
				r := row{Name: "Inspect", A: a, B: b, Key: key, Enabled: enabled}
				r.Before = [2][]uint64{counts(maps[a]), counts(maps[b])}
				if a == b && a != 0 {
					r.Before[1] = counts(maps[2])
				}
				func() {
					defer func() {
						if v := recover(); v != nil {
							if a != 0 || !enabled {
								panic(v)
							}
							r.Panic = true
						}
					}()
					r.Result = Inspect(maps[a], maps[b], key, enabled)
				}()
				r.After = [2][]uint64{counts(maps[a]), counts(maps[b])}
				emit(r)
			}
		}
	}
	for _, xs := range [][]byte{nil, {1}, {0, 255}, {0, 7, 2}} {
		r := row{Name: "Sized", Seed: ^uint64(0)}
		for _, b := range xs {
			r.Bytes = append(r.Bytes, uint64(b))
		}
		r.Result = Sized(xs, r.Seed)
		emit(r)
	}
}
