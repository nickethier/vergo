package dispatchframes

import (
	"fmt"
	"strconv"
	"testing"
)

func TestNative(t *testing.T) {
	for _, n := range []uint64{0, 7, 1 << 63, ^uint64(0)} {
		for _, b := range []bool{false, true} {
			fmt.Printf("interfaces/%d %d %t %d %t %d\n", strconv.IntSize, n, b, Across(n, b), Identity(n, b), Kinds(n, b))
		}
	}
}
