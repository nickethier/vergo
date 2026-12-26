package sorting

import (
	"slices"
	"sort"
	"strings"
)

// Caller sorts the memory of its caller.
func Caller(xs []int) []int { slices.Sort(xs); return xs }

// Shared reads an old name of the list after the sort.
func Shared(xs []int) int {
	ys := slices.Clone(xs)
	zs := ys
	slices.Sort(ys)
	if len(zs) == 0 {
		return 0
	}
	return zs[0]
}

// Part sorts everything but the first element.
func Part(xs []int) []int {
	ys := slices.Clone(xs)
	if len(ys) > 0 {
		slices.Sort(ys[1:])
	}
	return ys
}

// Other compares the elements of another list, which do not move.
func Other(xs, keys []int) []int {
	ys := slices.Clone(xs)
	sort.Slice(ys, func(i, j int) bool { return keys[i] < keys[j] })
	return ys
}

// Shares has a comparison that can divide by zero.
func Shares(xs []int, n int) []int {
	ys := slices.Clone(xs)
	sort.Slice(ys, func(i, j int) bool { return ys[i]/n < ys[j]/n })
	return ys
}

// Changing has a comparison that writes to the list.
func Changing(rows []Row) []Row {
	out := slices.Clone(rows)
	sort.Slice(out, func(i, j int) bool { out[i].Place = 0; return out[i].Points < out[j].Points })
	return out
}

// Floats could contain numbers that are not equal to themselves.
func Floats(xs []float64) []float64 { ys := slices.Clone(xs); slices.Sort(ys); return ys }

// ByCompare uses assembly.
func ByCompare(xs []string) []string {
	ys := slices.Clone(xs)
	slices.SortFunc(ys, strings.Compare)
	return ys
}

// Reversed sorts through an interface.
func Reversed(xs []int) []int {
	ys := slices.Clone(xs)
	sort.Sort(sort.Reverse(sort.IntSlice(ys)))
	return ys
}
