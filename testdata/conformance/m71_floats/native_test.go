package gauge

import (
	"encoding/json"
	"fmt"
	"math"
	"strconv"
	"testing"
)

// Bits hold floating-point numbers as Go stores them.
type row struct {
	Name    string
	In, Out []uint64
}

var edges = []uint64{
	0, 1 << 63, // 0 and -0
	1, 1<<63 | 1, // the smallest numbers
	1<<52 - 1, 1 << 52, // subnormal and normal
	math.Float64bits(1), math.Float64bits(math.Nextafter(1, 2)), math.Float64bits(-1),
	math.Float64bits(math.MaxFloat64), math.Float64bits(-math.MaxFloat64),
	math.Float64bits(math.Inf(1)), math.Float64bits(math.Inf(-1)),
	0x7ff0000000000001, 0xfff0000000000001, // signaling NaNs
	0x7ff8000000000000, 0xffffffffffffffff, // quiet NaNs
}

var edges32 = []uint32{
	0, 1 << 31, 1, 1<<31 | 1, 2, 1<<23 - 1, 1 << 23,
	math.Float32bits(0.1), math.Float32bits(0.1) + 1, math.Float32bits(1), math.Float32bits(1) + 1, math.Float32bits(-1),
	math.Float32bits(math.MaxFloat32), 1<<31 | math.Float32bits(math.MaxFloat32),
	0x7f800000, 0xff800000, 0x7f800001, 0xff800001, 0x7fc00000, 0xffffffff,
}

func word(b bool) uint64 {
	if b {
		return 1
	}
	return 0
}

// TestNativeFloats prints compiled Go observations for the differential test
// in internal/core.
func TestNativeFloats(t *testing.T) {
	show := func(name string, in []uint64, out ...uint64) {
		data, err := json.Marshal(row{name, in, out})
		if err != nil {
			t.Fatal(err)
		}
		fmt.Printf("floats/%d %s\n", strconv.IntSize, data)
	}
	bits := math.Float64bits
	for i, a := range edges {
		x := math.Float64frombits(a)
		show("Finite", []uint64{a}, word(Finite(x)))
		show("Magnitude", []uint64{a}, bits(Magnitude(x)))
		show("Opposite", []uint64{a}, bits(Opposite(x)))
		for j, b := range edges {
			y := math.Float64frombits(b)
			show("Order", []uint64{a, b}, uint64(Order(x, y)))
			if (i+j)%5 != 0 {
				continue // Order covers every pair.
			}
			r := Range{y, x, 255}
			raised := r.Raise(y)
			show("Range.Raise", []uint64{b, a, 255, b}, word(raised), bits(r.Low), bits(r.High), uint64(r.Changes))
			c := edges[(i+3*j)%len(edges)]
			show("Clamp", []uint64{a, b, c}, bits(Clamp(x, y, math.Float64frombits(c))))
			show("Largest", []uint64{a, b, c}, bits(Largest([]float64{x, y, math.Float64frombits(c)})))
			var above []uint64
			for _, x := range Above([]float64{x, math.Float64frombits(c)}, y) {
				above = append(above, bits(x))
			}
			show("Above", []uint64{a, c, b}, above...)
		}
	}
	for i := range 8 {
		show("Step", []uint64{uint64(i)}, uint64(math.Float32bits(Step(uint8(i)))))
	}
	for _, name := range []string{"standard", "reduced", "zero", "", "other", "reduce"} {
		var in []uint64
		for _, b := range []byte(name) {
			in = append(in, uint64(b))
		}
		show("Rate", in, bits(Rate(name)))
	}
	show("Largest", nil, bits(Largest(nil)))
	for i, a := range edges32 {
		x := math.Float32frombits(a)
		in := []uint64{uint64(a)}
		show("Ratio.Valid", in, word(Ratio(x).Valid()))
		show("Grade", in, uint64(Grade(Ratio(x))))
		show("Opposite32", in, uint64(math.Float32bits(Opposite32(x))))
		show("Next", in, uint64(math.Float32bits(Next(x))))
		for j, b := range edges32 {
			if (i+j)%3 != 0 {
				continue
			}
			show("Order32", []uint64{uint64(a), uint64(b)}, uint64(Order32(x, math.Float32frombits(b))))
		}
	}
}
