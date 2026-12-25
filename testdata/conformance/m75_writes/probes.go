// Package writes fills slices by index and takes parts of them.
package writes

// Doubled fills a slice of a known length.
func Doubled(xs []int) []int {
	out := make([]int, len(xs))
	for i, x := range xs {
		out[i] = 2 * x
	}
	return out
}

// Swapped reads and writes the elements of a literal.
func Swapped(a, b string) []string {
	s := []string{a, b}
	s[0], s[1] = s[1], s[0]
	return s
}

// Rest skips the first n elements. It panics when there are fewer.
func Rest(xs []int, n int) []int { return xs[n:] }

// Fields cuts s at the first n-1 separators, like strings.SplitN.
func Fields(s string, sep byte, n int) []string {
	parts := make([]string, n)
	i := 0
	for i < n-1 {
		m := 0
		for m < len(s) && s[m] != sep {
			m++
		}
		if m == len(s) {
			break
		}
		parts[i] = s[:m]
		s = s[m+1:]
		i++
	}
	parts[i] = s
	return parts[:i+1]
}

// Numbered writes one field of each element.
func Numbered(n int) []Pair {
	out := make([]Pair, n)
	for i := range out {
		out[i].N = i
	}
	return out
}
