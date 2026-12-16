package composites

import (
	"fmt"
	"strconv"
	"testing"
)

func TestNative(t *testing.T) {
	for _, a := range []Block[uint8]{{}, {3, 4}, {16, 0}, {255, 255}} {
		for _, b := range []Block[uint16]{{1, 2}, {256, 0}, {65535, 65535}} {
			fmt.Printf("energy/%d %d %d %d %d %d\n", strconv.IntSize, a[0], a[1], b[0], b[1], Energy(a, b))
		}
	}
}
