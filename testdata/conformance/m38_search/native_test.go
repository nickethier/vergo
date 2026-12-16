package search

import (
	"fmt"
	"strconv"
	"testing"
)

func TestNative(t *testing.T) {
	for _, xs := range [][]byte{nil, {}, {0}, {255}, {0, 1, 1, 0}, {255, 255, 1, 0}, {0, 0, 0, 255}} {
		for _, threshold := range []byte{0, 1, 255} {
			fmt.Printf("search/%d %x/%d %d %d %d\n", strconv.IntSize, xs, threshold, Named(xs), Method(xs, Threshold(threshold)), Capture(xs, threshold))
		}
	}
}
