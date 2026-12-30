package copies

import (
	"maps"
	"slices"
	"sort"
)

// A call gets a list that the function has replaced and changed.
func R1(xs []int, k int) int {
	xs = append(xs, 1)
	xs[0] = k
	return sum(xs, func(x int) int { return x + 1 })
}
func R2(xs []int, k int) int {
	xs = append([]int{1}, xs...)
	fill(xs, k)
	return sum(xs, func(x int) int { return x + 1 })
}
func R3(xs []int, k int) int {
	xs = append([]int{5, 1}, xs...)
	slices.Sort(xs)
	return sum(xs[:2], func(x int) int { return x + k })
}
func R4(xs []int, k int) (t int) {
	xs = append([]int{1}, xs...)
	xs[0] = k
	for x := range slices.Values(xs) {
		t = t*3 + x
	}
	return
}
func R5(xs []int, k int) (t int) {
	xs = append([]int{1}, xs...)
	xs[0] = k
	each(xs, func(x int) bool { t = t*3 + x; return t < 100 })
	return
}
func R6(xs []int, k int) int {
	xs = append([]int{1}, xs...)
	xs[0] = k
	return slices.IndexFunc(xs, func(x int) bool { return x == k })
}
func R7(xs []int, k int) int {
	xs = append([]int{1}, xs...)
	xs[0] = k
	f := func(x int) int { return x + xs[0] }
	return sum(xs, f)
}
func R8(b box, k int) int {
	b = box{Xs: append([]int{1}, b.Xs...), N: 2}
	b.Xs[0] = k
	return sumb(b, func(x int) int { return x + 1 })
}
func R9(b box, k int) int {
	b.Xs = append([]int{1}, b.Xs...)
	b.Xs[0] = k
	return sumb(b, func(x int) int { return x + 1 })
}
func R10(m map[string]int, k int) int {
	m = maps.Clone(m)
	if m == nil {
		m = map[string]int{}
	}
	m["a"] = k
	return summ(m, func(x int) int { return x + 1 })
}
func R11(m map[string]int, k int) int {
	m = map[string]int{"b": 2}
	m["a"] = k
	return summ(m, func(x int) int { return x + 1 })
}
func R12(a [3]int, k int) int {
	a = [3]int{a[1], 2, a[0]}
	a[0] = k
	return suma(a, func(x int) int { return x + 1 })
}
func R13(xs []int, k int) int {
	if len(xs) == 0 {
		xs = []int{1, 2}
	}
	xs[0] = k
	return sum(xs, func(x int) int { return x + 1 })
}
func R14(xs []int, k int) int {
	for range 2 {
		xs = append([]int{1}, xs...)
		xs[0] += k
	}
	return sum(xs, func(x int) int { return x + 1 })
}
func R15(xs []int, k int) int {
	t := 0
	for i := range 2 {
		xs = append([]int{i}, xs...)
		xs[0] += k
		t += sum(xs, func(x int) int { return x + 1 })
	}
	return t
}
func R16(xs, ys []int, k int) int {
	xs = append(ys[:0:0], ys...)
	xs = append(xs, 0)
	xs[0] = k
	return sum(xs, func(x int) int { return x + 1 }) - len(ys)
}
func R17(xs []int, k int) int {
	xs = append([]int{1}, xs...)
	ys := xs
	ys[0] = k
	return sum(xs, func(x int) int { return x + 1 })
}
func R18(xs []int, k int) int {
	xs = append([]int{1}, xs...)
	p := &xs[0]
	*p = k
	return sum(xs, func(x int) int { return x + 1 })
}
func R19(xs []int, k int) int {
	xs = append([]int{1}, xs...)
	xs[0], xs[len(xs)-1] = k, xs[0]
	return sum(xs, func(x int) int { return x + 1 })
}
func R20(xs []int, k int) int {
	ys := append([]int{1}, xs...)
	ys[0] = k
	xs = ys
	ys[0]++
	return sum(xs, func(x int) int { return x + 1 })
}
func R21(xs []int, k int) (n int) {
	defer func() { n += sum(xs, func(x int) int { return x }) }()
	xs = append([]int{1}, xs...)
	xs[0] = k
	return 1
}
func R22(xs []int, k int) int {
	xs = append([]int{3, 1}, xs...)
	xs[1] = k
	sort.Slice(xs, func(i, j int) bool { return xs[i] < xs[j] })
	return xs[0]
}
func R23(s string, k int) int {
	b := []byte(s)
	b = append([]byte{1}, b...)
	b[0] = byte(k)
	return slices.IndexFunc(b, func(c byte) bool { return c == byte(k) })
}
func R24(xs []int, k int) int {
	xs = append([]int{1}, xs...)
	xs[0] = k
	g := sum
	return g(xs, func(x int) int { return x + 1 })
}
func R25(xs []int, k int) int {
	xs = slices.Insert(slices.Clone(xs), 0, 4)
	xs[0] = k
	return sum(xs, func(x int) int { return x + 1 })
}
func R26(xs []int, k int) int {
	fs := []func(int) int{func(x int) int { return x + k }}
	xs = append([]int{1}, xs...)
	xs[0] = k
	return sum(xs, fs[0])
}
