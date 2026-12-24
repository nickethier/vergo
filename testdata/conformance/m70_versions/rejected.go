package versions

func fill(xs []int) int {
	for i := range xs {
		xs[i] = 1
	}
	return len(xs)
}

// Fills calls a loop that writes a slice.
func Fills(xs []int) int { return fill(xs) + fill(xs) }

func sum(xs []int) int {
	n := 0
	for _, x := range xs {
		n += x
	}
	return n
}

type totals struct{ n int }

func (t *totals) add(xs []int) {
	t.n += sum(xs) + sum(xs)
}

// Added calls loops in a method that writes its receiver.
func Added(xs []int) int {
	t := totals{}
	t.add(xs)
	return t.n
}
