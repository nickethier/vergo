package unwindchain

import (
	"fmt"
	"strconv"
	"testing"
)

func TestNativeChain(t *testing.T) {
	for _, before := range []uint64{9, ^uint64(0)} {
		for _, code := range []uint64{0, 4} {
			for _, stop := range []bool{false, true} {
				for _, fault := range []bool{false, true} {
					p := before
					r := Chain(&p, code, stop, fault)
					fmt.Printf("chain/%d %d %d %t %t %d %d\n", strconv.IntSize, before, code, stop, fault, r, p)
				}
			}
		}
	}
}
