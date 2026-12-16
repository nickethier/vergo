package composition

import (
	"encoding/json"
	"fmt"
	"strconv"
	"testing"
)

type observation struct {
	Name            string
	A, B            uint64
	Key, Enabled    bool
	Before, After   [2][]uint64
	N, Seed, Result uint64
	Bytes           []uint64
	Panic           bool
}

func (r observation) emit(t *testing.T) {
	t.Helper()
	data, err := json.Marshal(r)
	if err != nil {
		t.Fatal(err)
	}
	fmt.Printf("composition/%d %s\n", strconv.IntSize, data)
}

func counts(m map[bool]uint64) []uint64 {
	s := make([]uint64, 4)
	for i, key := range []bool{false, true} {
		if v, ok := m[key]; ok {
			s[2*i], s[2*i+1] = 1, v
		}
	}
	return s
}

func cell(c *Cell) []uint64 {
	if c == nil {
		return []uint64{0}
	}
	return []uint64{c.N}
}

func TestNativeComposition(t *testing.T) {
	for _, pair := range [][2]uint64{{0, 0}, {0, 1}, {1, 0}, {1, 1}, {1, 2}} {
		a, b := pair[0], pair[1]
		for _, enabled := range []bool{false, true} {
			x, y := &Cell{^uint64(0)}, &Cell{8}
			if a == 0 {
				x = nil
			}
			if b == 0 {
				y = nil
			}
			r := observation{Name: "Update", A: a, B: b, Enabled: enabled, Before: [2][]uint64{cell(x), cell(y)}}
			// An alias must ignore the second incoming snapshot.
			if a == b {
				y = x
			}
			r.Result = Update(x, y, enabled)
			r.After = [2][]uint64{cell(x), cell(y)}
			r.emit(t)

			for _, key := range []bool{false, true} {
				for _, present := range []bool{false, true} {
					m := map[bool]uint64{false: 0}
					if present {
						m[true] = ^uint64(0)
					}
					observer := map[bool]uint64{true: 8}
					if a == 0 {
						m = nil
					}
					if b == 0 {
						observer = nil
					}
					r := observation{Name: "Tick", A: a, B: b, Key: key, Enabled: enabled, Before: [2][]uint64{counts(m), counts(observer)}}
					if a == b {
						observer = m
					}
					func() {
						defer func() {
							if v := recover(); v != nil {
								if m != nil || !enabled {
									panic(v)
								}
								r.Panic = true
							}
						}()
						r.Result = Tick(m, key, enabled)
					}()
					r.After = [2][]uint64{counts(m), counts(observer)}
					r.emit(t)
				}
			}
		}
	}
	for _, xs := range [][]byte{nil, {7}, {0, 0}, {0, 255}, {9, 0}, {1, 2, 3}} {
		for _, seed := range []uint64{4, ^uint64(0)} {
			row := observation{Name: "Score", Seed: seed}
			for _, b := range xs {
				row.Bytes = append(row.Bytes, uint64(b))
			}
			func() {
				defer func() {
					if v := recover(); v != nil {
						if len(xs) >= 2 {
							panic(v)
						}
						row.Panic = true
					}
				}()
				row.Result = Score(xs, seed)
			}()
			if row.Panic != (len(xs) < 2) {
				t.Fatalf("Score(%v) panic=%t", xs, row.Panic)
			}
			row.emit(t)
		}
	}
	for _, n := range []uint8{0, 1, 3, 7} {
		for _, seed := range []uint64{4, ^uint64(0)} {
			observation{Name: "Repeat", N: uint64(n), Seed: seed, Result: Repeat(n, seed)}.emit(t)
		}
	}
}
