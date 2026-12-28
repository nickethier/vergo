package found

import (
	"cmp"
	"slices"
	"sort"
)

// A pointer from another function, to an element of a list that is sorted later.
// The sort puts another element in its place.

type row struct{ ID, N int }

func rowAt(rows []row, i int) *row     { return &rows[i] }
func intAt(xs []int, i int) *int       { return &xs[i] }
func byN(x, y row) int                 { return cmp.Compare(x.N, y.N) }
func held(rows []row) struct{ r *row } { return struct{ r *row }{&rows[1]} }

func SortedFunc(a, b int) int {
	rows := []row{{1, a}, {2, b}}
	r := rowAt(rows, 1)
	slices.SortFunc(rows, byN)
	return r.N
}
func SortedStableFunc(a, b int) int {
	rows := []row{{1, a}, {2, b}}
	r := rowAt(rows, 1)
	slices.SortStableFunc(rows, byN)
	return r.N
}
func SortedSlice(a, b int) int {
	rows := []row{{1, a}, {2, b}}
	r := rowAt(rows, 1)
	sort.Slice(rows, func(i, j int) bool { return rows[i].N < rows[j].N })
	return r.N
}
func SortedSliceStable(a, b int) int {
	rows := []row{{1, a}, {2, b}}
	r := rowAt(rows, 1)
	sort.SliceStable(rows, func(i, j int) bool { return rows[i].N < rows[j].N })
	return r.N
}
func SortedNumbers(a, b int) int { xs := []int{a, b}; x := intAt(xs, 1); slices.Sort(xs); return *x }
func SortedInts(a, b int) int    { xs := []int{a, b}; x := intAt(xs, 1); sort.Ints(xs); return *x }
func SortedHeld(a, b int) int {
	rows := []row{{1, a}, {2, b}}
	h := held(rows)
	slices.SortFunc(rows, byN)
	return h.r.N
}
func SortedInLoop(a, b int) int {
	rows := []row{{1, a}, {2, b}}
	n := 0
	for range 2 {
		r := rowAt(rows, 1)
		n = n*3 + r.N
		slices.SortFunc(rows, byN)
		n = n*3 + r.N
	}
	return n
}
func SortedCopy(a, b int) int {
	rows := []row{{1, a}, {2, b}}
	r := rowAt(rows, 1)
	other := slices.Clone(rows)
	slices.SortFunc(other, byN)
	return r.N*3 + other[0].N
}
func SortedOther(a, b int) int {
	rows, xs := []row{{1, a}, {2, b}}, []int{b, a}
	r := rowAt(rows, 1)
	slices.Sort(xs)
	return r.N*3 + xs[0]
}
