// Package splits cuts strings at a separator.
package splits

import "strings"

func Fields(s string) []string { return strings.Split(s, ",") }
func Count(s string) int       { return len(strings.Split(s, ":")) }
func First(s string) string    { return strings.Split(s, ":")[0] }
func Lines(s string) []string  { return strings.SplitAfter(s, "\n") }
func Items(s string) []string  { return strings.Split(s, ", ") }

func Setting(line string) (key, value string, ok bool) {
	parts := strings.SplitN(line, "=", 2)
	if len(parts) != 2 {
		return "", "", false
	}
	return parts[0], parts[1], true
}

// Known counts the parts that are "x".
func Known(s string) int {
	n := 0
	for _, p := range strings.Split(s, ",") {
		if p == "x" {
			n++
		}
	}
	return n
}

// Keys splits each part again.
func Keys(s string) []string {
	var keys []string
	for _, p := range strings.Split(s, ",") {
		keys = append(keys, strings.Split(p, "=")[0])
	}
	return keys
}

func extend(xs []int, n int) []int {
	for i := range n {
		xs = append(xs, i)
	}
	return xs
}

func Extended(n int) []int {
	var xs []int
	for i := range n {
		xs = extend(xs, i)
	}
	return xs
}

func Twice(xs []int, n int) []int { return extend(extend(xs, n), 1) }

func at(xs []int, i int) bool { return xs[i] > 5 }

// Above calls a function that can panic with a slice.
func Above(xs []int, n int) int {
	count := 0
	for i := range n {
		if at(xs, i) {
			count++
		}
	}
	return count
}

// Total converts a sum that is a constant on one path.
func Total(xs []int, from int) uint {
	total := uint64(0)
	if from == 0 {
		total += sum(xs)
	}
	return uint(total)
}

func sum(xs []int) uint64 {
	total := uint64(0)
	for _, x := range xs {
		total += uint64(x)
	}
	return total
}
