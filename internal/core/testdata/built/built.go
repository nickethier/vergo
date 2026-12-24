// Package built holds functions that make slices and return them.
package built

type Item struct {
	Name string
	N    int
	Tags []int
}

func Evens(xs []int) []int {
	out := make([]int, 0, len(xs))
	for _, x := range xs {
		if x%2 == 0 {
			out = append(out, x)
		}
	}
	return out
}

func EvenWords(xs []uint64) []uint64 {
	var out []uint64
	for _, x := range xs {
		if x%2 == 0 {
			out = append(out, x)
		}
	}
	return out
}

// Names appends two elements at a time.
func Names(items []Item) []string {
	names := make([]string, 0, 8)
	for _, it := range items {
		names = append(names, it.Name, "!")
	}
	return names
}

// Keep builds a slice of structs beside a number.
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

// Halves builds two slices, which have their own memory.
func Halves(xs []int) (low, high []int) {
	low = make([]int, 0, len(xs))
	high = make([]int, 0, len(xs))
	for _, x := range xs {
		if x < 0 {
			low = append(low, x)
		} else {
			high = append(high, x)
		}
	}
	return low, high
}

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

// Longest reads slices that the loop replaces.
func Longest(xs []int) int {
	var run []int
	best := 0
	for i, x := range xs {
		if i > 0 && x < run[len(run)-1] {
			run = nil
		}
		run = append(run, x)
		best = max(best, len(run))
	}
	return best
}

// Older reads a slice after append extends it.
func Older(n int) (int, []int) {
	a := make([]int, 1, 4)
	b := append(a, n)
	return len(a) + a[0], b
}

func Sized(n, m int) []bool        { return make([]bool, n, m) }
func Fixed(n int) []string         { return make([]string, n, 3) }
func Pair(a, b int) []int          { return []int{a, b} }
func Nothing() []Item              { return nil }
func Items(n int, s string) []Item { return []Item{{Name: s, N: n}, {N: 2, Tags: []int{n}}, {}} }
func Join(a, b []int) []int        { return append(append([]int{}, a...), b...) }
func Bytes(s string) []byte        { return append([]byte(nil), s...) }
func Spelled(b []byte, s string) []byte {
	return append(append([]byte("x"), b...), s...)
}

// Same returns its argument, which the caller can only read.
func Same(xs []int) []int { return xs }

// Last uses the result of a loop, and Added appends to it.
func Last(xs []int) int {
	if out := Evens(xs); len(out) > 0 {
		return out[len(out)-1]
	}
	return -1
}
func Added(xs []int, n int) []int { return append(Evens(xs), n) }
