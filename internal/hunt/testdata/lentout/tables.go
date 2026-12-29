// Package lentout mixes calls that hand memory to code from outside with logs, maps of
// lists and lists of functions.
package lentout

import (
	"log"
	"slices"
)

type S interface {
	Save(b []int) error
	Each(f func(x int) bool) error
}
type row struct {
	Name string
	Xs   []int
}
type idx struct {
	lists map[string][]int
	fs    map[string]func(int) int
	N     int
}

func ElemHanded(s S, n int) int {
	m := map[string][]int{"a": {n, 2}}
	s.Save(m["a"])
	return m["a"][0]
}
func ListsIn(s S, k string) int {
	x := &idx{lists: map[string][]int{}}
	_ = s.Each(func(n int) bool { x.lists[k] = append(x.lists[k], n); x.N++; return true })
	return len(x.lists[k])*10 + x.N
}
func CountIn(s S) int {
	m := map[int]int{}
	_ = s.Each(func(n int) bool { m[n]++; return len(m) < 3 })
	return len(m)
}
func FuncsIn(s S, n int) int {
	var fs []func(int) int
	_ = s.Each(func(x int) bool { fs = append(fs, func(y int) int { return x + y }); return true })
	for _, f := range fs {
		n = f(n)
	}
	return n
}
func FuncOnce(s S, n int) int {
	f := func(y int) int { return y }
	_ = s.Each(func(x int) bool { f = func(y int) int { return x + y }; return true })
	return f(n)
}
func FuncList2(s S, n int) int {
	fs := []func(int) int{func(y int) int { return y + 1 }}
	_ = s.Each(func(x int) bool {
		gs := append(fs, func(y int) int { return x + y })
		n = gs[len(gs)-1](n)
		return true
	})
	return n + len(fs)
}
func TableIn(s S, n int) int {
	x := &idx{fs: map[string]func(int) int{}}
	_ = s.Each(func(v int) bool { x.fs["a"] = func(y int) int { return v + y }; return true })
	if f := x.fs["a"]; f != nil {
		return f(n)
	}
	return -1
}
func Logged(s S, xs []int) int {
	log.Printf("%v", xs)
	_ = s.Save(xs)
	log.Printf("%v", xs)
	return 1
}
func InsertAfter(s S, a, b int) int {
	xs := []int{a, b}
	ys := slices.Insert(xs, 1, 5)
	s.Save(xs)
	return ys[0]
}
