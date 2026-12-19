package alias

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
	backing := []uint64{^uint64(0), 1 << 63, 3, 4}
	for _, x := range [][]uint64{nil, {}, backing[:0], backing[:1], {7}, backing[:2], backing[:3], backing} {
		before := slices.Clone(x[:cap(x)])
		split := Split(x)
		checkStorage(t, split, x)
		emit("Split", observe(split, 0, 0), observe(x, 1, 0))
		for name, fn := range map[string]func([]uint64) []uint64{"Slide": Slide, "Watch": Watch} {
			out := fn(x)
			if !slices.Equal(x[:cap(x)], before) {
				t.Fatal("changed borrowed input")
			}
			checkStorage(t, out, x)
			emit(name, observe(out, 0, 1), observe(x, 1, 0))
		}
	}
}
