package closures

import (
	"fmt"
	"strconv"
	"testing"
)

func TestNative(t *testing.T) {
	for _, a := range []uint64{0, 4, ^uint64(0)} {
		for _, b := range []uint64{a, 8, ^uint64(0) - 1} {
			for _, step := range []uint64{0, 2, ^uint64(0)} {
				x, y, z := Observe(a, b, step)
				fmt.Printf("observe/%d %d %d %d %d %d %d\n", strconv.IntSize, a, b, step, x, y, z)
				x, y, z = Adjust(a, b, step)
				fmt.Printf("adjust/%d %d %d %d %d %d %d\n", strconv.IntSize, a, b, step, x, y, z)
			}
		}
	}
}
