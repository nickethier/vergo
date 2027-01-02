package main

import "testing"

func TestFloatSortRules(t *testing.T) {
	// Run the false rule through Lean even when Go can falsify it.
	// A NaN followed by zero breaks numeric order.
	proveRules(t, `package pay

import "slices"

func Ordered(xs []float64) []float64 {
	ys := slices.Clone(xs)
	slices.Sort(ys)
	return ys
}
`, `package pay

import "math"

func RuleOrder(xs []float64, i, j int) bool {
	if i < 0 || i > j || j >= len(xs) {
		return true
	}
	ys := Ordered(xs)
	return math.IsNaN(ys[i]) || ys[i] <= ys[j]
}

func RulePercentile(xs []float64) bool {
	ys := Ordered(xs)
	if len(ys) == 0 {
		return true
	}
	// Both indices are zero for a singleton. Avoid multiplying by 95.
	last := len(ys) - 1
	m, p := ys[last/2], ys[last-last/20]
	return math.IsNaN(m) || m <= p
}

func RuleSingleton(xs []float64) bool {
	if len(xs) != 1 || math.IsNaN(xs[0]) {
		return true
	}
	return Ordered(xs)[0] == xs[0]
}

func RuleFalseNaN(xs []float64) bool {
	ys := Ordered(xs)
	return len(ys) < 2 || ys[0] <= ys[1]
}
`, 4)
}
