package mutation

import (
	"fmt"
	"math"
	"math/rand/v2"
	"strconv"
	"testing"
)

// Compile the fixture itself at the target width and emit both inputs and
// observations. The host compares them with the IR and both Lean translations.
func TestNativeConditional(t *testing.T) {
	fmt.Printf("width %d\n", strconv.IntSize)
	stats := func(a, b Stats) {
		p := a
		p.Accumulate(b)
		fmt.Println("accumulate", a.Keys, a.Depth, a.Bytes, b.Keys, b.Depth, b.Bytes, p.Keys, p.Depth, p.Bytes)
	}
	stats(Stats{1, 2, 3}, Stats{6, 5, 4})
	stats(Stats{math.MaxInt, math.MinInt, math.MinInt}, Stats{1, math.MaxInt, -1})
	stats(Stats{math.MaxInt32, math.MaxInt, 0}, Stats{1, math.MinInt, math.MaxInt})
	stats(Stats{-1, -7, 3}, Stats{-5, -7, -8})
	adjust := func(n uint64, tag uint16) {
		for flag, up := range []bool{false, true} {
			c := Counter{n, tag}
			old, next := c.Adjust(up)
			fmt.Println("adjust", n, tag, flag, old, next, c.N, c.Tag)
		}
	}
	adjust(0, 3)
	adjust(math.MaxUint64, math.MaxUint16)
	r := rand.New(rand.NewPCG(12, 42))
	randomStats := func() Stats { return Stats{int(r.Uint64()), int(r.Uint64()), int(r.Uint64())} }
	for range 8 {
		stats(randomStats(), randomStats())
		adjust(r.Uint64(), uint16(r.Uint32()))
	}
}
