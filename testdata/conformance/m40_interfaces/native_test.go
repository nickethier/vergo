package interfaces

import (
	"fmt"
	"strconv"
	"testing"
)

func TestNative(t *testing.T) {
	for _, n := range []uint64{0, 1, 7, 1 << 63, ^uint64(0)} {
		for _, b := range []bool{false, true} {
			for _, p := range []bool{false, true} {
				m := n
				if b {
					m++
				}
				fmt.Printf("interfaces/%d %d %d %t %t %d %d %d %t %t\n", strconv.IntSize, n, m, b, p, Dispatch(n, p), Switch(n, b, p), Assert(n, p), Equal(n, m, p), Alias(n, p))
			}
		}
	}
}
