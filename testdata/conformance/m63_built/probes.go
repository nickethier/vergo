// Package built makes slices in the ways that everyday helpers do.
package built

type Item struct {
	Name string
	N    int
}

// Evens keeps the even numbers.
func Evens(xs []int) []int {
	out := make([]int, 0, len(xs))
	for _, x := range xs {
		if x%2 == 0 {
			out = append(out, x)
		}
	}
	return out
}

// Keep returns the items with at least min and counts the others.
func Keep(items []Item, min int) (kept []Item, dropped int) {
	for _, it := range items {
		if it.N < min {
			dropped++
			continue
		}
		kept = append(kept, it)
	}
	return kept, dropped
}

// Split cuts s at every separator.
func Split(s string, sep byte) []string {
	var parts []string
	start := 0
	for i := 0; i < len(s); i++ {
		if s[i] == sep {
			parts = append(parts, s[start:i])
			start = i + 1
		}
	}
	return append(parts, s[start:])
}

// Flags panics when n is negative.
func Flags(n int) []bool { return make([]bool, n) }

// Added appends to a slice that another function made.
func Added(xs []int, n int) []int { return append(Evens(xs), n) }

// Same returns its argument, which the caller can only read.
func Same(xs []int) []int { return xs }

// Reuse writes its argument.
func Reuse(xs []int) []int {
	out := xs[:0]
	for _, x := range xs {
		if x > 0 {
			out = append(out, x)
		}
	}
	return out
}
