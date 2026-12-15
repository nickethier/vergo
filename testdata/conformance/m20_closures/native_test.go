package closures

import (
	"fmt"
	"math"
	"strconv"
	"testing"
)

func TestNativeClosure(t *testing.T) {
	fmt.Println("width", strconv.IntSize)
	for _, v := range [][3]uint64{{0, 1, 2}, {0, 2, 1}, {1, 0, 2}, {1, 2, 0}, {2, 0, 1}, {2, 1, 0}, {0, 0, 0}, {math.MaxUint64, 0, math.MaxUint64}, {1 << 63, 1 << 63, 1 << 32}} {
		for i, d := range []bool{false, true} {
			a, b, c := Sort3(v[0], v[1], v[2], d)
			fmt.Println("sort", v[0], v[1], v[2], i, a, b, c)
		}
	}
}
