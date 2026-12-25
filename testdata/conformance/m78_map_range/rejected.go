package visits

// Go picks a new order for every loop, so two loops over the same map can see
// different orders. The list in the model has only one.

func First(m map[string]int) string {
	for k := range m {
		return k
	}
	return ""
}

func TwoCalls(m map[string]int) bool { return First(m) == First(m) }

func TwoLoops(m map[string]int) bool {
	first, second := "", ""
	for k := range m {
		first = k
	}
	for k := range m {
		second = k
	}
	return first == second
}

func LoopThenCall(m map[string]int) bool {
	first := ""
	for k := range m {
		first = k
		break
	}
	return first == First(m)
}

func Repeated(m map[string]int, n int) int {
	total := 0
	for range n {
		total += Total(m)
	}
	return total
}

func Nested(m map[string]int) int {
	pairs := 0
	for range m {
		for range m {
			pairs++
		}
	}
	return pairs
}

func TwoArguments(m map[string]int) bool { return SameKeys(m, m) }

// The list of a new map is in the order of its writes, and not in any order.

func Local(n int) int { return Total(map[string]int{"a": 1, "b": n}) }

func LocalFirst(a, b string) string { return First(map[string]int{a: 1, b: 2}) }

func Chosen(a, b map[string]int, first bool) int {
	m := a
	if first {
		m = b
	}
	total := 0
	for _, n := range m {
		total += n
	}
	return total
}

func Drop(m map[string]int) {
	for k, n := range m {
		if n == 0 {
			delete(m, k)
		}
	}
}

type Settings struct{ Limits map[string]int }

func (s Settings) Total() int {
	total := 0
	for _, n := range s.Limits {
		total += n
	}
	return total
}
