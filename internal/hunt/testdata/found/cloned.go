package found

import "maps"

// A list that is cloned into a new variable which a function literal changes. The
// copy of the code put the clone into another variable, so the shared one stayed
// empty.
func times(n int, f func(int)) {
	for i := range n {
		f(i)
	}
}

func ClonedList(a []int, n int) int {
	x := make([]int, len(a))
	copy(x, a)
	times(n&3, func(i int) { x = append(x, i) })
	return len(x)
}

// The same with a map.
func ClonedMap(m map[int]int, stop bool) int {
	x := maps.Clone(m)
	func() {
		if stop {
			x = nil
		}
	}()
	return len(x)
}
