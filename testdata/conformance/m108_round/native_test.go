package rounding

import (
	"encoding/json"
	"fmt"
	"math"
	"math/rand/v2"
	"strconv"
	"testing"
)

// samples returns numbers near the edges of rounding, and random ones.
func samples() []float64 {
	xs := []float64{0, math.SmallestNonzeroFloat64, 0x1p-1022, 0x1p-1022 - 0x1p-1074, 0.49999999999999994, 1<<62 + 1, math.MaxFloat64, math.Inf(1)}
	for _, whole := range []float64{0, 1, 2, 3, 99, 1<<31 - 1, 1 << 31, 1 << 32, 1 << 51, 1<<52 - 1, 1 << 52, 1<<53 - 1, 1 << 53, 1 << 63} {
		for _, x := range []float64{whole - 1, whole - 0.5, whole, whole + 0.5} {
			xs = append(xs, x, math.Nextafter(x, math.Inf(-1)), math.Nextafter(x, math.Inf(1)))
		}
	}
	for _, x := range xs {
		xs = append(xs, -x)
	}
	// NaNs with other bits, also ones that stop some processors.
	for _, bits := range []uint64{0x7ff8000000000001, 0x7ff0000000000001, 0xfff0000000000001, 0xffffffffffffffff} {
		xs = append(xs, math.Float64frombits(bits))
	}
	r := rand.New(rand.NewPCG(10, 8))
	for range 2000 {
		xs = append(xs, math.Float64frombits(r.Uint64()))
	}
	// Few of those have a fraction beside a whole part.
	for i := range 1000 {
		xs = append(xs, math.Float64frombits(r.Uint64()&(1<<63|1<<52-1)|uint64(1020+i%57)<<52))
	}
	return xs
}

func show(name string, in []uint64, out uint64) {
	data, err := json.Marshal(struct {
		Name string
		In   []uint64
		Out  uint64
	}{name, in, out})
	if err != nil {
		panic(err)
	}
	fmt.Printf("whole/%d %s\n", strconv.IntSize, data)
}

// TestNativeWholeNumbers prints what compiled Go returns for the differential
// test in internal/core.
func TestNativeWholeNumbers(t *testing.T) {
	xs := samples()
	for i, x := range xs {
		in := []uint64{math.Float64bits(x)}
		show("Floor", in, math.Float64bits(Floor(x)))
		show("Ceil", in, math.Float64bits(Ceil(x)))
		show("Trunc", in, math.Float64bits(Trunc(x)))
		show("Round", in, math.Float64bits(Round(x)))
		show("Even", in, math.Float64bits(Even(x)))
		if i%5 == 0 {
			y := xs[(i*7+1)%len(xs)]
			show("Passed", in, math.Float64bits(Passed(x)))
			show("Price", in, math.Float64bits(Price(x)))
			show("Steps", []uint64{in[0], math.Float64bits(y)}, math.Float64bits(Steps(x, y)))
			show("Narrow", []uint64{uint64(math.Float32bits(float32(x)))}, uint64(math.Float32bits(Narrow(float32(x)))))
		}
	}
	ints := []int{-1, 0, 1, 2, 3, 7, 8, 200, 201, 1000, 1<<24 + 1, math.MaxInt32 - 1, math.MaxInt32, math.MaxInt/2 + 1}
	for _, whole := range ints {
		for _, part := range ints {
			if part <= whole { // An int may not hold other percentages.
				show("Percent", []uint64{uint64(part), uint64(whole)}, uint64(Percent(part, whole)))
			}
			show("Pages", []uint64{uint64(part), uint64(whole)}, uint64(Pages(part, whole)))
		}
	}
}
