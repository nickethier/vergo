package steps

func set(xs []int, i int) int { xs[i] = 1; return i }

// Fill calls a function that writes a slice.
func Fill(xs []int, n int) int {
	for i := range n {
		set(xs, i)
	}
	return n
}
