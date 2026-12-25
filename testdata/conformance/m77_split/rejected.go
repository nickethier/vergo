package split

import "strings"

// Both appends twice to its argument, in functions with loops.
func Both(xs []int, n int) ([]int, []int) { return extend(xs, n), extend(xs, 2) }

// Lagging returns the result of the visit before the last one. The last visit
// wrote over it.
func Lagging(xs []int, n int) []int {
	var last, now []int
	for i := range n {
		last, now = now, extend(xs, i)
	}
	if len(now) == 0 {
		return nil
	}
	return last
}

// Behind reads an element after extend may have written over it.
func Behind(xs []int, n int) int {
	out := extend(xs[:1], n)
	return len(out) + xs[1]
}

// Variable splits at a separator that is an input.
func Variable(s, sep string) []string { return strings.Split(s, sep) }

// Longer splits at two bytes.
func Longer(s string) []string { return strings.Split(s, ", ") }
