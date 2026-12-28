// Package x has loops over maps that the functions made. Those that depend on the order of the keys are refused.
package x

import "strings"

func parse(xs []string) map[string]string {
	m := map[string]string{}
	for _, x := range xs {
		k, v, _ := strings.Cut(x, "=")
		m[k] = strings.TrimSpace(v)
	}
	return m
}
func counts(xs []int) map[int]int {
	m := map[int]int{}
	for _, x := range xs {
		m[x]++
	}
	return m
}
func All(xs []string) bool {
	for k, v := range parse(xs) {
		if v == "" || !strings.HasPrefix(k, "a") {
			return false
		}
	}
	return true
}
func Found(xs []string) bool {
	found := false
	m := parse(xs)
	for k := range m {
		if len(k) > 1 {
			found = true
			break
		}
	}
	return found
}
func Sum(xs []int) (int, int) {
	n, t := 0, 0
	for k, v := range counts(xs) {
		if v < 2 {
			continue
		}
		n++
		t += k * v
	}
	return n, t
}
func SumExit(xs []int) int {
	t := 0
	for k, v := range counts(xs) {
		d := k - v
		if d == 1 {
			return -1
		} else if d > 3 {
			t -= d
		}
	}
	return t
}
func First(xs []int) int { // refused
	for k := range counts(xs) {
		return k
	}
	return 0
}
func Div(xs []int) bool { // refused
	for k, v := range counts(xs) {
		if 1/k > 3 {
			return true
		}
		if v > 1 {
			return true
		}
	}
	return false
}
func Two(xs []int) int { // refused
	for k := range counts(xs) {
		if k == 1 {
			return 1
		}
		if k == 2 {
			return 2
		}
	}
	return 0
}
func SumBreak(xs []int) int { // refused
	t := 0
	for k := range counts(xs) {
		t += k
		if k > 3 {
			break
		}
	}
	return t
}
func Reads(xs []int) int { // refused
	t := 0
	for k := range counts(xs) {
		if t > 2 {
			continue
		}
		t += k
	}
	return t
}
func Flag(xs []int) (a, b bool) {
	for k, v := range counts(xs) {
		if k > 1 {
			a = true
		}
		if v > 1 {
			b = true
		}
	}
	return
}
func Reset(xs []int) (a bool) { // refused
	for k := range counts(xs) {
		if k > 1 {
			a = true
		} else {
			a = false
		}
	}
	return
}
func Size(xs []int) int {
	n := 0
	for range counts(xs) {
		n++
	}
	return n
}
func Values(xs []int) int {
	n := 0
	for _, v := range counts(xs) {
		if v%2 == 1 {
			n += v
		}
	}
	return n
}
func Deleted(xs []int, x int) int {
	m := counts(xs)
	delete(m, x)
	m[3] = 7
	n := 0
	for k, v := range m {
		n += k ^ v
	}
	m[4] = 1
	return n + len(m)
}
func Closure(xs []int) int {
	n := 0
	add := func(k int) { n += k }
	for k := range counts(xs) {
		add(k)
	}
	return n
}
func Outer(xs []int) int {
	t := 0
	for i := range xs {
		for k := range counts(xs[:i]) {
			if k == i {
				t++
			}
		}
	}
	return t
}
func ExitLoop(xs []int) int {
	t := 0
	for i := range xs {
		bad := false
		for k := range counts(xs[:i]) {
			if k == i {
				bad = true
				break
			}
		}
		if bad {
			break
		}
		t++
	}
	return t
}
func Shadow(xs []int) int {
	n := 0
	for k, n := range counts(xs) {
		n := n + k
		n++
		if n > 3 {
			return 5
		}
	}
	return n
}
