// Package gauge copies and compares floating-point numbers.
package gauge

import "math"

// Clamp returns a NaN x unchanged, because both comparisons are then false.
func Clamp(x, lo, hi float64) float64 {
	if x < lo {
		return lo
	}
	if x > hi {
		return hi
	}
	return x
}

// Order sets one bit for each comparison that holds.
func Order(a, b float64) (m uint8) {
	if a < b {
		m |= 1
	}
	if a <= b {
		m |= 2
	}
	if a > b {
		m |= 4
	}
	if a >= b {
		m |= 8
	}
	if a == b {
		m |= 16
	}
	if a != b {
		m |= 32
	}
	return m
}

func Order32(a, b float32) (m uint8) {
	if a < b {
		m |= 1
	}
	if a <= b {
		m |= 2
	}
	if a > b {
		m |= 4
	}
	if a >= b {
		m |= 8
	}
	if a == b {
		m |= 16
	}
	if a != b {
		m |= 32
	}
	return m
}

type Ratio float32

func (r Ratio) Valid() bool { return r >= 0 && r <= 1 }

// Grade compares with constants that have no exact binary form. The smallest
// float32 above zero is 1e-45.
func Grade(r Ratio) int {
	switch r {
	case 0:
		return 1
	case 0.1:
		return 2
	case 1e-45:
		return 3
	}
	return 4
}

// Finite calls two functions from package math.
func Finite(x float64) bool { return !math.IsNaN(x) && !math.IsInf(x, 0) }

// Magnitude works on the bits of the number, in package math.
func Magnitude(x float64) float64 { return math.Abs(x) }

func Opposite(x float64) float64 { return -x }

func Opposite32(x float32) float32 { return -x }

// Next is the next larger float32, for finite positive numbers.
func Next(x float32) float32 { return math.Float32frombits(math.Float32bits(x) + 1) }

type Range struct {
	Low, High float64
	Changes   uint8
}

// Raise writes a field through a pointer.
func (r *Range) Raise(x float64) bool {
	if x > r.High {
		r.High = x
		r.Changes++
		return true
	}
	return false
}

// Largest skips NaNs.
func Largest(xs []float64) float64 {
	best := -math.MaxFloat64
	for _, x := range xs {
		if x > best {
			best = x
		}
	}
	return best
}

// Rejected operations.

// Fused can round once or twice, depending on the processor.
func Fused(x, y, z float64) float64 { return x*y + z }

// Widen changes the bits, although the number stays the same.
func Widen(x float32) float64 { return float64(x) }

// Count rounds large integers.
func Count(n int64) float64 { return float64(n) }

// Smaller has rules of its own for NaN and -0.
func Smaller(x, y float64) float64 { return min(x, y) }

// Same compares structs that hold floating-point numbers.
func Same(a, b Range) bool { return a == b }

// Lookup hashes a floating-point key.
func Lookup(x float64) int {
	m := map[float64]int{1: 2}
	return m[x]
}

// Boxed compares inside an interface.
func Boxed(x, y float64) bool {
	var a, b any = x, y
	return a == b
}

// Above builds a slice of numbers.
func Above(xs []float64, limit float64) []float64 {
	var out []float64
	for _, x := range xs {
		if x > limit {
			out = append(out, -x)
		}
	}
	return out
}

var rates = map[string]float64{"standard": 0.2, "reduced": 0.055, "zero": 0}

// Rate reads a package variable.
func Rate(name string) float64 { return rates[name] }

var steps = [...]float32{0.1, 1 << 24, 16777217, 1e-46}

func Step(i uint8) float32 { return steps[i&3] }
