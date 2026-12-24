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

// The functions below write elements and take parts of slices.

func Counted(n int) []int {
	out := make([]int, n)
	for i := range out {
		out[i] = i
	}
	return out
}
func Doubled(xs []int) []int {
	out := make([]int, len(xs))
	for i, x := range xs {
		out[i] = 2 * x
	}
	return out
}
func Swapped(a, b string) []string { s := []string{a, b}; s[0], s[1] = s[1], s[0]; return s }
func Reversed(xs []string) []string {
	out := make([]string, len(xs))
	for i, x := range xs {
		out[len(xs)-1-i] = x
	}
	return out
}
func SplitN(s string, sep byte, n int) []string {
	a := make([]string, n)
	i := 0
	for i < n-1 {
		m := 0
		for m < len(s) && s[m] != sep {
			m++
		}
		if m == len(s) {
			break
		}
		a[i] = s[:m]
		s = s[m+1:]
		i++
	}
	a[i] = s
	return a[:i+1]
}
func Tail(xs []int) []int {
	if len(xs) == 0 {
		return xs
	}
	return xs[1:]
}
func Suffix(xs []string) int {
	n := 0
	for len(xs) > 0 {
		xs = xs[1:]
		n++
	}
	return n
}

// Marked writes structs and reads them back.
func Marked(items []Item, n int) []Item {
	out := make([]Item, len(items))
	for i := range items {
		out[i] = items[i]
		if i > 0 && out[i-1].N == n {
			out[i] = Item{Name: "after"}
		}
	}
	return out
}

// Filled writes one element twice and reads between the writes.
func Filled(n int) ([]int, int) {
	out := make([]int, 2)
	out[1] = n
	old := out[1]
	out[1] = 7
	return out, old + out[1]
}

// Grown writes before it appends.
func Grown(xs []int) []int {
	out := make([]int, 1, 9)
	out[0] = len(xs)
	return append(out, xs...)
}

// Numbered writes fields of elements, also through one address.
func Numbered(items []Item, n int) []Item {
	out := make([]Item, len(items)+1)
	for i := range items {
		out[i] = items[i]
		out[i].N += n
		if i > 0 {
			p := &out[i-1]
			p.Name = items[i].Name
			p.N++
		}
	}
	out[len(items)].Tags = []int{n}
	return out
}

// Paired writes an element and its fields in turn.
func Paired(a, b int) ([]Item, int) {
	out := []Item{{Name: "a"}, {}}
	out[1].N = a
	old := out[1]
	out[0] = old
	out[0].N = b
	out[1].Name = "b"
	return out, old.N + out[0].N
}

// Pointed reads and writes an element through an address taken before.
func Pointed(n int) ([]Item, int) {
	out := make([]Item, 2)
	p := &out[1]
	before := p.N
	out[1] = Item{Name: "new", N: n}
	p.N++
	after := p.N
	out[0] = *p
	p.Name = "last"
	return out, before + after
}
