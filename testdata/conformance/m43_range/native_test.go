package stable

import (
	"fmt"
	"strconv"
	"testing"
)

func TestNativeRange(t *testing.T) {
	for _, p := range [][2]uint8{{0, 0}, {0, 255}, {1, 2}, {1, 255}, {255, 255}} {
		fmt.Printf("range/%d %d %d %d %t\n", strconv.IntSize, p[0], p[1], Sum(p[0], p[1]), First())
	}
	for _, p := range [][3]uint8{{0, 0, 0}, {1, 2, 4}, {0, 255, 1}, {128, 128, 7}, {255, 255, 255}} {
		fmt.Printf("orders/%d %d %d %d %d %d %t\n", strconv.IntSize, p[0], p[1], p[2], Sum3(p[0], p[1], p[2]), Order(), Twice())
	}
}
