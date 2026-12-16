package pointers

import (
	"fmt"
	"strconv"
	"testing"
)

func TestNativeSelect(t *testing.T) {
	for _, ids := range [][3]int{
		{0, 0, 0}, {0, 0, 3}, {0, 2, 0}, {0, 2, 2}, {0, 2, 3},
		{1, 0, 0}, {1, 0, 1}, {1, 0, 3}, {1, 1, 0}, {1, 1, 1}, {1, 1, 3},
		{1, 2, 0}, {1, 2, 1}, {1, 2, 2}, {1, 2, 3},
	} {
		for flags := range 4 {
			x, y, z := Cell{^uint64(0)}, Cell{11}, Cell{17}
			cells := []*Cell{nil, &x, &y, &z}
			a, b, c := cells[ids[0]], cells[ids[1]], cells[ids[2]]
			result := Select(a, b, c, flags&1 != 0, flags&2 != 0)
			after := [3]uint64{x.N, y.N, z.N}
			for i, id := range ids {
				if id != 0 {
					after[i] = cells[id].N
				}
			}
			fmt.Printf("select/%d %d %d %d %d %d %d %d %d\n", strconv.IntSize, ids[0], ids[1], ids[2], flags, result, after[0], after[1], after[2])
		}
	}
}
