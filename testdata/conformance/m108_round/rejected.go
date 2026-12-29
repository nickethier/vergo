package rounding

import "math"

// Bits shows which NaN the function returns. That depends on the processor.
func Bits(x float64) uint64 { return math.Float64bits(math.Round(x)) }

// Negative reads the sign of a NaN.
func Negative(x float64) bool { return math.Signbit(math.Ceil(x)) }

// EvenHalf calls a function whose source reads the bits of a quotient.
func EvenHalf(x float64) float64 { return math.RoundToEven(x / 2) }

// Fraction needs a function that Go writes in assembly for some processors.
func Fraction(x float64) float64 {
	_, f := math.Modf(x)
	return f
}
