package found

// Replaced makes a new list for its parameter, changes it and lends it. Vergo
// once gave the function the old list.
func Replaced(xs []int) int {
	xs = append([]int{1}, xs...)
	xs[0] = 7
	return applied(xs, func(x int) int { return x + 1 })
}

func applied(xs []int, f func(int) int) int {
	total := 0
	for _, x := range xs {
		total += f(x)
	}
	return total
}
