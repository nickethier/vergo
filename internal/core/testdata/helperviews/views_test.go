package helperviews

import (
	"encoding/json"
	"fmt"
	"slices"
	"strconv"
	"testing"
)

type view struct {
	Data, Spare    []uint64
	Origin, Offset uint64
}

func observe(s []uint64, origin, offset uint64) view {
	return view{s, s[len(s):cap(s)], origin, offset}
}

func TestNativeStorage(t *testing.T) {
	backing := []uint64{7, 1 << 63, ^uint64(0), 4, 5, 6}
	for _, x := range [][]uint64{nil, {}, backing[:0], backing[:1], backing[:2], backing[:3], backing[:4], backing} {
		before := slices.Clone(x[:cap(x)])
		var cells [6]uint64
		copy(cells[:], x)
		// Derive both moves from the original cells to catch accidental
		// forward or reverse streaming through overlapping storage.
		a, b, c, d, e, f := cells[0], cells[1], cells[2], cells[3], cells[4], cells[5]
		observed := []uint64{b, c, d, e, f}
		after := make([]uint64, 4)
		if len(x) <= 2 {
			after[1] = 9
			copy(after[2:], x)
			copy(observed[1:], x)
		}
		for _, tc := range []struct {
			name    string
			fn      func([]uint64) []uint64
			offset  uint64
			visible int
			want    []uint64
		}{
			{"ShiftRight", ShiftRight, 0, 4, []uint64{a, b, a, b, c, d}},
			{"ShiftLeft", ShiftLeft, 0, 4, []uint64{c, d, e, f, e, f}},
			{"WatchAppend", WatchAppend, 1, 2, observed},
			{"AfterReturn", AfterReturn, 0, 4, after},
			{"SavedRead", SavedRead, 0, 2, []uint64{b, 17}},
			{"IndexWrite", IndexWrite, 1, 3, []uint64{b, c, a, e, f}},
			{"ThroughHelper", ThroughHelper, 0, 4, []uint64{a, b, b, c, d, e}},
			{"Spare", Spare, uint64(len(x)), 0, before[len(x):]},
		} {
			out := tc.fn(x)
			if len(out) != tc.visible || !slices.Equal(out[:cap(out)], tc.want) || !slices.Equal(before, x[:cap(x)]) {
				t.Fatalf("%s(%v): got %v, spare %v, input %v", tc.name, before, out, out[len(out):cap(out)], x[:cap(x)])
			}
			origin := uint64(0)
			if tc.name == "Spare" {
				origin = 1
				if (out == nil) != (x == nil) || cap(out) > 0 && &out[:cap(out)][0] != &x[:cap(x)][len(x)] {
					t.Fatal("lost borrowed spare identity")
				}
			} else {
				// Compare every accessible cell, including spare cells of
				// empty inputs and nonzero offsets into the result.
				for i := range x[:cap(x)] {
					for j := range out[:cap(out)] {
						if &x[:cap(x)][i] == &out[:cap(out)][j] {
							t.Fatalf("%s retained borrowed storage", tc.name)
						}
					}
				}
			}
			row := struct {
				Name string
				In   []view
				Out  view
			}{tc.name, []view{observe(x, 1, 0)}, observe(out, origin, tc.offset)}
			data, err := json.Marshal(row)
			if err != nil {
				t.Fatal(err)
			}
			fmt.Printf("storage/%d %s\n", strconv.IntSize, data)
		}
	}
}

// Changing only the index must change the observer, even though the destination
// is a view returned by another function.
func TestIndexWriteMutation(t *testing.T) {
	x := []uint64{7}
	y := make([]uint64, 6)
	copy(y, x)
	saved := y[1:4]
	dst := window(y[1:], 1)
	dst[0] = y[0]
	if good := IndexWrite(x); !slices.Equal(good, []uint64{0, 0, 7}) || !slices.Equal(saved, []uint64{0, 7, 0}) {
		t.Fatalf("good write: %v, wrong index: %v", good, saved)
	}
}
