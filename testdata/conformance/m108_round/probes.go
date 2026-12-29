// Package rounding turns floating-point numbers into whole ones with package math.
package rounding

import "math"

// Percent returns the nearest whole percentage. A half goes away from 0.
func Percent(done, total int) int {
	if total <= 0 {
		return 0
	}
	return int(math.Round(100 * float64(done) / float64(total)))
}

// Pages counts the pages of a list. The last page may not be full.
func Pages(items, size int) int {
	if items <= 0 || size <= 0 {
		return 0
	}
	return int(math.Ceil(float64(items) / float64(size)))
}

// Price rounds an amount to whole cents.
func Price(amount float64) float64 { return math.Round(amount*100) / 100 }

// Steps counts the whole steps in a distance.
func Steps(distance, step float64) float64 { return math.Floor(distance / step) }

func Floor(x float64) float64 { return math.Floor(x) }
func Ceil(x float64) float64  { return math.Ceil(x) }
func Trunc(x float64) float64 { return math.Trunc(x) }
func Round(x float64) float64 { return math.Round(x) }

// Even has no definition of its own. Vergo translates the source of the function.
func Even(x float64) float64 { return math.RoundToEven(x) }

// Narrow goes through float64, because package math has nothing for float32.
func Narrow(x float32) float32 { return float32(math.Floor(float64(x))) }

func apply(f func(float64) float64, x float64) float64 { return f(x) }

// Passed calls the function through a parameter.
func Passed(x float64) float64 { return apply(math.Trunc, x) }

// Either calls a function that only a run can tell.
func Either(up bool, x float64) float64 {
	f := math.Floor
	if up {
		f = math.Ceil
	}
	return f(x)
}
