package writes

// Head can reach past the length of xs, up to its capacity.
func Head(xs []int, n int) []int { return xs[:n] }

// Spare can reach past the length of the slice it makes.
func Spare(n int) []int {
	out := make([]int, 1, 9)
	return out[:n]
}

// Pop leaves spare capacity behind, which the next append writes.
func Pop(xs []int) int {
	stack := make([]int, 0, 4)
	for _, x := range xs {
		stack = append(stack, x)
		stack = stack[:len(stack)-1]
	}
	return len(stack)
}

// Prefix appends over the second element.
func Prefix(n int) int {
	s := []int{1, 2}
	t := append(s[:1], n)
	return s[1] + t[0]
}

// Overlap changes the slice that it returns through another one.
func Overlap(n int) []int {
	out := make([]int, 2)
	tail := out[1:]
	out[1] = n
	return tail
}

// Copied may return the memory it writes, because it may append nothing.
func Copied(n int, xs []int) []int {
	out := []int{1}
	longer := append(out, xs...)
	out[0] = n
	return longer
}

// Both returns two slices of the same memory.
func Both(n int) ([]int, []int) {
	out := make([]int, 2, 9)
	longer := append(out, 1)
	out[0] = n
	return out, longer
}

// Either writes a slice after another name may hold it.
func Either(xs []int, made bool) []int {
	out := make([]int, 2)
	result := xs
	if made {
		result = out
	}
	out[0] = 1
	return result
}

// Stale reads a field through an address taken before the write, and gets the
// new value.
func Stale(n int) int {
	out := make([]Pair, 2)
	p := &out[0]
	out[0] = Pair{N: n}
	return p.N
}

// Pair is an element of a slice of structs.
type Pair struct{ N int }

// Hidden writes a slice that a method has stored in a struct.
func Hidden(n int) []int {
	var b Box
	out := make([]int, 2)
	if b.Set(out) {
		out[0] = n
	}
	return b.Items
}

// Box keeps a slice.
type Box struct{ Items []int }

// Set stores items and reports whether there are any.
func (b *Box) Set(items []int) bool {
	b.Items = items
	return len(items) > 0
}
