// Package sorting has functions that sort with Go's standard library.
package sorting

import (
	"cmp"
	"slices"
	"sort"
	"strings"
)

// Row is a line of a result list.
type Row struct{ Points, Place int }

// SortInts returns the numbers in order and leaves xs alone.
func SortInts(xs []int) []int {
	ys := slices.Clone(xs)
	slices.Sort(ys)
	return ys
}

// Ranking puts the rows with most points first. It says nothing about ties.
func Ranking(rows []Row) []Row {
	out := slices.Clone(rows)
	sort.Slice(out, func(i, j int) bool { return out[i].Points > out[j].Points })
	return out
}

// Settled is a ranking in which ties keep their order.
func Settled(rows []Row) []Row {
	out := append([]Row(nil), rows...)
	slices.SortStableFunc(out, func(a, b Row) int { return cmp.Compare(b.Points, a.Points) })
	return out
}

// Table keeps its own rows.
type Table struct{ rows []Row }

// Sort orders the rows by points and then by place.
func (t *Table) Sort() {
	sort.SliceStable(t.rows, func(i, j int) bool {
		if t.rows[i].Points != t.rows[j].Points {
			return t.rows[i].Points > t.rows[j].Points
		}
		return t.rows[i].Place < t.rows[j].Place
	})
}

// rowsOf makes a row of each byte.
func rowsOf(s string) []Row {
	var out []Row
	for i := range len(s) {
		out = append(out, Row{int(s[i]) - 100, i})
	}
	return out
}

func points(rows []Row) []int {
	var out []int
	for _, r := range rows {
		out = append(out, r.Points)
	}
	return out
}

func places(rows []Row) []int {
	var out []int
	for _, r := range rows {
		out = append(out, r.Place)
	}
	return out
}

// The functions below take a text, for the comparison with compiled Go. Those
// that sort without keeping ties in place return only what the order decides.

func Letters(s string) string { b := []byte(s); slices.Sort(b); return string(b) }

func Numbers(s string) []int { xs := points(rowsOf(s)); sort.Ints(xs); return xs }

func Words(s string) string {
	var words []string
	for i := range len(s) {
		words = append(words, s[i:min(i+2, len(s))])
	}
	sort.Strings(words)
	all := ""
	for _, w := range words {
		all += w
	}
	return all
}

func Ranked(s string) []int { return points(Ranking(rowsOf(s))) }

func byPoints(a, b Row) int { return a.Points - b.Points }

func Lowest(s string) []int {
	rows := rowsOf(s)
	slices.SortFunc(rows, byPoints)
	return points(rows)
}

func Ties(s string) []int { return places(Settled(rowsOf(s))) }

func Board(s string) []int {
	t := Table{rowsOf(s)}
	t.Sort()
	return places(t.rows)
}

// Near sorts by the distance to a number that the comparison keeps.
func Near(s string) []int {
	rows, to := rowsOf(s), len(s)
	slices.SortStableFunc(rows, func(a, b Row) int {
		return cmp.Compare((a.Points-to)*(a.Points-to), (b.Points-to)*(b.Points-to))
	})
	return places(rows)
}

// Floats can contain values that are not equal to themselves.
func Floats(xs []float64) []float64 { ys := slices.Clone(xs); slices.Sort(ys); return ys }

// ByCompare calls a function that ends in assembly.
func ByCompare(xs []string) []string {
	ys := slices.Clone(xs)
	slices.SortFunc(ys, strings.Compare)
	return ys
}

// Part sorts everything but the first element.
func Part(xs []int) []int {
	ys := slices.Clone(xs)
	if len(ys) > 0 {
		slices.Sort(ys[1:])
	}
	return ys
}
