// Package clones copies maps and slices into variables that a function literal
// changes, or that code both replaces and changes.
package clones

import "maps"

func each(ks []string, f func(string)) {
	for _, k := range ks {
		f(k)
	}
}

func Map(m map[string]int, ks []string) (int, int) {
	x := maps.Clone(m)
	each(ks, func(k string) {
		if k == "" {
			x = map[string]int{"b": 1}
		}
	})
	return len(x), x["b"]
}

func MapNil(m map[string]int, ks []string) (int, int) {
	x := maps.Clone(m)
	n := 0
	each(ks, func(k string) { n += x[k]; x = nil })
	return len(x), n
}

func MapMade(m map[string]int, ks []string) (int, int, int) {
	x := maps.Clone(m)
	if x == nil {
		x = map[string]int{}
	}
	each(ks, func(k string) { x[k]++ })
	return len(x), x["b"], m["b"]
}

func MapSet(m, o map[string]int, ks []string) (int, int) {
	x := maps.Clone(m)
	each(ks, func(k string) { x = o })
	x = maps.Clone(m)
	return len(x), len(o)
}

func MapNamed(m map[string]int, ks []string) (x map[string]int, n int) {
	x = maps.Clone(m)
	each(ks, func(k string) {
		if n++; n > 2 {
			x = nil
		}
	})
	return x, n
}

func List(a []int, ks []string) (int, int) {
	x := make([]int, len(a))
	copy(x, a)
	each(ks, func(k string) { x = append(x, len(k)) })
	sum := 0
	for _, v := range x {
		sum += v
	}
	return len(x), sum
}

func ListSet(a, b []int, ks []string) (int, int) {
	x := make([]int, len(a))
	copy(x, a)
	each(ks, func(k string) { x = append(x, len(k)) })
	n := len(x)
	x = make([]int, len(b))
	copy(x, b)
	return n, len(x)
}

func ListLoop(a []int) (int, int) {
	x := make([]int, len(a))
	copy(x, a)
	for i := range x {
		x = append(x, i)
		if i > 3 {
			break
		}
		x[0]++
	}
	sum := 0
	for _, v := range x {
		sum += v
	}
	return len(x), sum
}

func ListLiteral(a []int, n int) (int, int) {
	x := make([]int, len(a))
	copy(x, a)
	set := func(i int) {
		if i >= 0 && i < len(x) {
			x[i]++
			x = append(x, i)
		}
	}
	set(0)
	set(n)
	sum := 0
	for _, v := range x {
		sum += v
	}
	return len(x), sum
}

type row struct {
	cells []int
	n     int
}

func ListRows(a []row, n int) (int, int) {
	x := make([]row, len(a))
	copy(x, a)
	if len(x) == 0 {
		return 0, 0
	}
	x[0].cells = append([]int{n}, x[0].cells...)
	x = append(x, row{n: n})
	x[0].n++
	return len(x), len(x[0].cells)
}
