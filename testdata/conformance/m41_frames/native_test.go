package frames

import (
	"fmt"
	"strconv"
	"testing"
)

func TestNativeFrames(t *testing.T) {
	for _, before := range []uint64{0, 9, ^uint64(0)} {
		for _, n := range []uint64{0, 4, 1 << 63, ^uint64(0)} {
			for _, fail := range []bool{false, true} {
				p := before
				result := Across(&p, n, fail)
				fmt.Printf("frames/%d %d %d %t %d %d\n", strconv.IntSize, before, n, fail, result, p)
			}
		}
	}
}
