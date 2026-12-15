package storage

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

func observe[T ~uint64](s []T, origin, offset uint64) view {
	words := make([]uint64, cap(s))
	for i, x := range s[:cap(s)] {
		words[i] = uint64(x)
	}
	return view{words[:len(s)], words[len(s):], origin, offset}
}

// Inspect addresses while all the arguments are still live. Zero-capacity
// slices have no accessible cell that could establish an alias.
func checkStorage[T ~uint64](t *testing.T, out []T, inputs ...[]T) {
	t.Helper()
	for _, in := range inputs {
		for i := range in[:cap(in)] {
			for j := range out[:cap(out)] {
				if &in[:cap(in)][i] == &out[:cap(out)][j] {
					t.Fatal("result shares storage with a borrowed argument")
				}
			}
		}
	}
}

func TestNativeStorage(t *testing.T) {
	emit := func(name string, out view, in ...view) {
		data, err := json.Marshal(struct {
			Name string
			Out  view
			In   []view
		}{name, out, in})
		if err != nil {
			t.Fatal(err)
		}
		fmt.Printf("storage/%d %s\n", strconv.IntSize, data)
	}
	shared := Pgids{1, 2, 3, 4, 5}
	for _, pair := range [][2]Pgids{
		{nil, nil}, {Pgids{}, Pgids{}}, {nil, {3, 4}}, {{2, 3}, nil},
		{{1, 4}, {2, 3}}, {{2, 2, 2}, {2, 2}}, {{0, 1 << 63}, {1, ^Pgid(0)}},
		{shared[:3], shared[1:4]}, {shared, shared},
	} {
		x, y := pair[0], pair[1]
		a, b := slices.Clone(x[:cap(x)]), slices.Clone(y[:cap(y)])
		out := x.Merge(y)
		if !slices.Equal(a, x[:cap(x)]) || !slices.Equal(b, y[:cap(y)]) {
			t.Fatal("merge changed input")
		}
		checkStorage(t, out, x, y)
		emit("Pgids.Merge", observe(out, 0, 0), observe(x, 1, 0), observe(y, 2, 0))
	}
	backing := []uint64{0, 1 << 63, ^uint64(0), 9}
	for _, s := range [][]uint64{nil, {}, backing[:0], backing[:1], backing[:3], backing} {
		before := slices.Clone(s[:cap(s)])
		shift, grow, spare := Shift(s), Grow(s), Spare(s)
		if !slices.Equal(before, s[:cap(s)]) {
			t.Fatal("changed input")
		}
		checkStorage(t, shift, s)
		checkStorage(t, grow, s)
		if len(spare) > 0 && &spare[0] != &s[:cap(s)][len(s)] {
			t.Fatal("lost spare alias")
		}
		in := observe(s, 1, 0)
		emit("Shift", observe(shift, 0, 0), in)
		emit("Grow", observe(grow, 0, 0), in)
		emit("Spare", observe(spare, 1, uint64(len(s))), in)
	}
}
