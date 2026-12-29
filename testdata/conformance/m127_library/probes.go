// Package library uses small parts of Go's library that Vergo could not model:
// sorts of floating-point numbers, searches for a set of characters, slog
// values and a few functions of package slices.
package library

import (
	"cmp"
	"maps"
	"math"
	"slices"
	"sort"
)

// number returns a floating-point number for each byte, for the tests.
func number(c byte) float64 {
	switch c {
	case 'n':
		return math.NaN()
	case 'z':
		return math.Copysign(0, -1)
	case 'i':
		return math.Inf(1)
	case 'j':
		return math.Inf(-1)
	}
	return (float64(c) - 48) / 4
}

func numbers(s string) []float64 {
	var out []float64
	for i := 0; i < len(s); i++ {
		out = append(out, number(s[i]))
	}
	return out
}

// code tells apart what an order of numbers can tell apart. Two that are tied
// have the same code.
func code(x float64) int {
	switch {
	case x != x:
		return -1000
	case x > 1000:
		return 1000
	case x < -1000:
		return -999
	}
	return int(x * 4)
}

func codes(xs []float64) []int {
	var out []int
	for _, x := range xs {
		out = append(out, code(x))
	}
	return out
}

func Ordered(xs []float64) []float64 {
	ys := slices.Clone(xs)
	slices.Sort(ys)
	return ys
}

func Sorted(s string) []int { return codes(Ordered(numbers(s))) }

// Copied fills a new slice, as code does that is older than slices.Clone.
func Copied(s string) []int {
	xs := numbers(s)
	ys := make([]float64, len(xs))
	copy(ys, xs)
	sort.Float64s(ys)
	return codes(ys)
}

// Narrow sorts numbers of the smaller type.
func Narrow(s string) []int {
	var xs []float32
	for i := 0; i < len(s); i++ {
		xs = append(xs, float32(number(s[i])))
	}
	slices.Sort(xs)
	var out []int
	for _, x := range xs {
		out = append(out, code(float64(x)))
	}
	return out
}

func Compared(s string) []int {
	xs := numbers(s)
	slices.SortFunc(xs, func(a, b float64) int { return cmp.Compare(b, a) })
	return codes(xs)
}

// Middle is a median.
func Middle(s string) int {
	xs := Ordered(numbers(s))
	if len(xs) == 0 {
		return 0
	}
	return code(xs[len(xs)/2])
}

// Highest panics without a number.
func Highest(xs []float64) float64 { return slices.Max(xs) }

func Ends(s string) (int, int) {
	xs := numbers(s)
	if len(xs) == 0 {
		return 0, 0
	}
	return code(slices.Min(xs)), code(Highest(xs))
}

func Least(x, y float64) float64   { return min(x, y) }
func Most(x, y float64) float64    { return max(x, y) }
func Least32(x, y float32) float32 { return min(x, y) }
func Most32(x, y float32) float32  { return max(x, y) }

func Clamp(x, low, high float32) float32 { return min(max(x, low), high) }

// Prices visits a map in one order, because 0 and -0 are tied.
func Prices(prices map[string]float64) []float64 { return slices.Sorted(maps.Values(prices)) }
