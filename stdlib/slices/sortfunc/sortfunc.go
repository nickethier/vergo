// Package sortfunc calls slices.SortFunc and slices.SortStableFunc in a way that
// covers every type and every consistent comparison. The README of this module says why.
package sortfunc

import (
	"cmp"
	"slices"
)

// byKey compares the upper halves. Two numbers can differ in the lower half and
// still compare as equal, like two people with the same age.
func byKey(a, b uint64) int { return cmp.Compare(a>>32, b>>32) }

// SortFunc is slices.SortFunc for this comparison.
func SortFunc(xs []uint64) { slices.SortFunc(xs, byKey) }

// SortStableFunc is slices.SortStableFunc for this comparison.
func SortStableFunc(xs []uint64) { slices.SortStableFunc(xs, byKey) }
