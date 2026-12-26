// Package floatbits reads the bits of numbers next to arithmetic. The model does
// not say which NaN arithmetic returns, so only some of these have one.
package floatbits

import (
	"math"
	"slices"
)

func bits(x float64) uint64 { return math.Float64bits(x) }

// The bits come from an input, or do not show which NaN there is.

func Input(x, y float64) (uint64, float64) { return bits(x) ^ bits(-y), x + y }
func Magnitude(x, y float64) float64       { return math.Abs(x + y) }
func TakeSign(x, y float64) float64        { return math.Copysign(x+y, x) }
func TakeSign32(x, y float32) float32 {
	return math.Float32frombits(math.Float32bits(x+y)&^(1<<31) | math.Float32bits(x)&(1<<31))
}
func Fraction(x float64) (whole, frac float64) { return math.Modf(x) }

// The bits can show which NaN there is.

func Sum(x, y float64) uint64        { return math.Float64bits(x + y) }
func Call(x float64) uint64          { return bits(x) + bits(x+1) }
func Result(x float64) uint64        { return bits(next(x)) }
func SignOfSum(x, y float64) float64 { return math.Copysign(x, x+y) }
func Wide(x float32) uint64          { return bits(float64(x)) }

func next(x float64) float64 { return x + 1 }

func Joined(x, y float64) float64 {
	return math.Float64frombits(math.Float64bits(x+y)&^(1<<63) | math.Float64bits(x)&1)
}

func Either(x, y float64, add bool) uint64 {
	if add {
		x += y
	}
	return bits(x)
}

func Loop(n int, x float64) uint64 {
	last := uint64(0)
	for i := 0; i < n; i++ {
		x += 1
		last = bits(x)
	}
	return last
}

func order(a, b float64) int { return int(bits(a)>>60) - int(bits(b)>>60) }

func Sorted(x, y float64) ([]float64, int) {
	list := []float64{x + y, x}
	slices.SortFunc(list, order)
	return list, order(x, y)
}
