package deletion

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

func TestNativeStorage(t *testing.T) {
	backing := []uint64{^uint64(0), 1 << 63, 3, 4, 5}
	for _, x := range [][]uint64{nil, backing[:1], backing[:4]} {
		before := slices.Clone(backing)
		for i := 0; i <= len(x); i++ {
			for j := i; j <= len(x); j++ {
				lo, hi := make([]uint64, i), make([]uint64, j)
				out := Delete(x, lo, hi)
				if !slices.Equal(backing, before) {
					t.Fatal("borrowed storage changed")
				}
				for k := range out[:cap(out)] {
					for l := range backing {
						if &out[:cap(out)][k] == &backing[l] {
							t.Fatal("borrowed output")
						}
					}
				}
				row, err := json.Marshal(struct {
					Name string
					Out  view
					In   []view
				}{
					"Delete", view{Data: out, Spare: out[len(out):cap(out)]},
					[]view{{Data: x, Spare: x[len(x):cap(x)]}, {Data: lo}, {Data: hi}},
				})
				if err != nil {
					t.Fatal(err)
				}
				fmt.Printf("storage/%d %s\n", strconv.IntSize, row)
			}
		}
	}
}

func TestInvalidBounds(t *testing.T) {
	for _, bounds := range [][2]int{{1, 0}, {0, 2}, {2, 2}} {
		func() {
			defer func() {
				if recover() == nil {
					t.Fatal("missing bounds panic")
				}
			}()
			Delete([]uint64{7}, make([]uint64, bounds[0]), make([]uint64, bounds[1]))
		}()
	}
}
