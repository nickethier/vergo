package built

// Two appends to one slice write the same memory when it has room, so b[1] can
// be 2.
func Two() (b, c []int) {
	a := make([]int, 1, 4)
	b = append(a, 1)
	c = append(a, 2)
	return b, c
}

// Unused changes the result through an append that nothing uses.
func Unused() []int {
	a := make([]int, 1, 4)
	b := append(a, 1)
	_ = append(a, 2)
	return b
}

// Behind appends to the slice that the loop kept from the visit before.
func Behind(n int) []int {
	var a, b []int
	for i := 0; i < n; i++ {
		b = a
		a = append(a, i)
	}
	b = append(b, 9)
	return a
}

func pair() (a, b []int) {
	a = make([]int, 1, 4)
	return a, a
}

// Shared appends to two results that share memory.
func Shared() ([]int, []int) {
	a, b := pair()
	return append(a, 1), append(b, 2)
}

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

// Missing tells nil from empty, which Vergo does since milestone 130.
func Missing(n int) bool { return Flags(n) == nil }
