package library

import "slices"

// Closest compares points, so 0 and -0 are the same and no two NaNs are.
func Closest(xs []float64) []float64 { return slices.Compact(slices.Clone(xs)) }
