package specialization

import (
	"fmt"
	"strconv"
	"testing"
)

func TestNative(t *testing.T) {
	for _, x := range []Octet{0, 1, 127, 128, 255} {
		for _, y := range []Word{0, 1, 256, 65535} {
			xs := Words{y, Word(x), y}
			key := Flag(x%2 == 1)
			narrow, present := Lookup(map[Flag]Word{true: y}, key)
			wide, found := Lookup(Counts{true: Count(y) << 32}, key)
			fmt.Println("oracle", strconv.IntSize, x, y, Mixed(x, y), SameWidth(x, Code(y)), At(xs, 1), Find(xs, Word(x)), narrow, present, wide, found)
		}
	}
}
