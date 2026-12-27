// Package x has loops over iterators, and function literals that write to maps or change variables. Most are accepted.
package x

import (
	"iter"
	"maps"
	"slices"
	"strings"
)

func upto(n int) iter.Seq[int] {
	return func(yield func(int) bool) {
		for i := 0; i < n&7; i++ {
			if !yield(i) {
				return
			}
		}
	}
}
func pairs(xs []int) iter.Seq2[int, int] {
	return func(yield func(int, int) bool) {
		for i, x := range xs {
			if x != 0 && !yield(i, x) {
				return
			}
		}
	}
}
func filter(seq iter.Seq[int], keep func(int) bool) iter.Seq[int] {
	return func(yield func(int) bool) {
		for v := range seq {
			if keep(v) && !yield(v) {
				return
			}
		}
	}
}
func once(n int) iter.Seq[int] {
	return func(yield func(int) bool) {
		for n > 0 {
			n--
			if !yield(n) {
				return
			}
		}
	}
}
func two(a, b int) iter.Seq[int] {
	return func(yield func(int) bool) {
		if !yield(a) || !yield(b) {
			return
		}
		yield(a + b)
	}
}

func plain(yield func(int) bool) {
	yield(4)
	yield(5)
}

func Sum(n int) int {
	t := 0
	for v := range upto(n) {
		t += v
	}
	return t
}
func Early(n, x int) int {
	for v := range upto(n) {
		if v == x {
			return v * 10
		}
	}
	return -1
}
func Break(n, x int) int {
	t := 0
	for v := range upto(n) {
		if v == x {
			break
		}
		if v == 2 {
			continue
		}
		t += v
	}
	return t
}
func Labels(n int) int {
	t := 0
outer:
	for v := range upto(n) {
		for w := range upto(v) {
			if w == 2 {
				continue outer
			}
			if v == 5 {
				break outer
			}
			for range 2 {
				t += w
				if t > 20 {
					continue outer
				}
			}
		}
		t++
	}
	return t
}
func Pairs(xs []int) (int, int) {
	a, b := 0, 0
	for i, x := range pairs(xs) {
		if i > 2 {
			break
		}
		a += i
		b = b*3 + x
	}
	return a, b
}
func Filter(n, k int) int {
	t := 0
	for v := range filter(filter(upto(n), func(x int) bool { return x != k }), func(x int) bool { return x%2 == 1 }) {
		if v == 5 {
			break
		}
		t = t*10 + v
	}
	return t
}
func Once(n int) int {
	seq := once(n & 7)
	t := 0
	for v := range seq {
		t += v
		if v == 3 {
			break
		}
	}
	for v := range seq {
		t = t*10 + v
	}
	return t
}
func Two(a, b, x int) int {
	t := 0
	for v := range two(a, b) {
		if v == x {
			return t
		}
		t = t*3 + v
	}
	return -t
}
func Plain() int {
	t := 0
	for v := range plain {
		t += v
	}
	return t
}
func Last(n int) int {
	var v int
	for v = range upto(n) {
	}
	return v
}
func Split(s string) (int, string) {
	n, last := 0, ""
	for p := range strings.SplitSeq(s, ".") {
		n++
		last = p
	}
	return n, last
}
func Lines(s string) int {
	n := 0
	for l := range strings.Lines(s) {
		n = n*10 + len(l)
	}
	return n
}
func Fields(s string) int {
	n := 0
	for l := range strings.FieldsSeq(s) {
		n = n*10 + len(l)
	}
	return n
}
func Collect(n int) []int { return slices.Collect(upto(n)) }
func Sorted(xs []int) []int {
	return slices.Sorted(filter(slices.Values(xs), func(x int) bool { return x > 1 }))
}
func Backward(xs []int) int {
	t := 0
	for i, x := range slices.Backward(xs) {
		t = t*3 + x + i
	}
	return t
}
func CollectSplit(s string) []string { return slices.Collect(strings.SplitSeq(s, ",")) }
func Mapped(xs []int) int {
	m := maps.Collect(pairs(xs))
	return m[0] + 2*m[1]
}
func Capture(n int) int {
	var fs []int
	t := 0
	for v := range upto(n) {
		add := func(k int) { t += k * v }
		add(1)
		add(2)
		fs = append(fs, t)
	}
	return t + len(fs)
}
func AddMap(a, b string) map[string]int {
	out := map[string]int{}
	add := func(k string, n int) {
		if k != "" {
			out[k] = n
		}
	}
	add(a, 1)
	add(b, 2)
	return out
}
func Dedupe(xs []string) []string {
	seen := map[string]bool{}
	first := func(s string) bool {
		if seen[s] {
			return false
		}
		seen[s] = true
		return true
	}
	var out []string
	for _, x := range xs {
		if first(x) {
			out = append(out, x)
		}
	}
	return out
}
func Each(xs []string) map[string]int {
	out := map[string]int{}
	each(xs, func(s string) { out[s]++ })
	return out
}
func each(xs []string, f func(string)) {
	for _, x := range xs {
		f(x)
	}
}
func numbers(from int) func() int { return func() int { from++; return from } }
func Numbers(n int) int {
	next := numbers(n)
	other := numbers(n + 5)
	return next() + next()*10 + other()*100
}

type cfg struct{ port, n int }

func withPort(p int) func(*cfg) {
	return func(c *cfg) {
		if p <= 0 {
			p = 80
		}
		p++
		c.port = p
	}
}
func mk(opts ...func(*cfg)) cfg {
	c := cfg{port: 1}
	for _, o := range opts {
		o(&c)
		o(&c)
	}
	return c
}
func Port(p, q int) int    { c := mk(withPort(p), withPort(q)); return c.port }
func PortDirect(p int) int { return mk(withPort(p)).port }

func Collects(n, k int) int {
	xs := slices.Collect(filter(once(n&7), func(x int) bool { k++; return x != k }))
	return len(xs)*100 + k
}
func Words(s string) int {
	n := 0
	count := func(p string) { n += len(p) }
	for p := range strings.SplitSeq(s, "b") {
		if p == "" {
			continue
		}
		count(p)
	}
	return n
}

type node struct {
	xs []int
	n  int
}

func (t *node) all(yield func(int) bool) {
	for _, x := range t.xs {
		t.n++
		if !yield(x) {
			return
		}
	}
	t.n += 100
}
func Method(xs []int, k int) (int, int) {
	t := &node{xs: xs}
	s := 0
	for x := range t.all {
		if x == k {
			break
		}
		s += x + t.n
	}
	return s, t.n
}
func Reuse(xs []int) int {
	t := node{xs: xs}
	for x := range t.all {
		t.n += x
	}
	for range t.all {
		if t.n > 50 {
			return t.n
		}
	}
	return -t.n
}
func Swap(a, b int) (int, int) {
	for x := range two(a, b) {
		a, b = b, x
	}
	return a, b
}
func Closure2(a int) int {
	x := a
	bump := func(by int) int { x += by; return x }
	m := map[int]int{}
	put := func(k int) int { m[k] = bump(k); return len(m) }
	r := put(1)
	r += put(a) * 10
	if put(2) == 3 {
		r += 1000
	}
	return r + m[1]*3 + x
}
func Named(xs []int) (total int, ok bool) {
	m := map[int]bool{}
	add := func(x int) (n int, seen bool) {
		if m[x] {
			return 7, true
		}
		m[x] = true
		n = len(m)
		return
	}
	for _, x := range xs {
		n, seen := add(x)
		if seen {
			ok = true
			return
		}
		total += n
	}
	return total, false
}

type led struct{ A, B []int }

func (l led) All() iter.Seq[int] {
	return func(yield func(int) bool) {
		for _, v := range l.A {
			if !yield(v) {
				return
			}
		}
		for _, v := range l.B {
			if !yield(v) {
				return
			}
		}
	}
}
func (l led) Total() int {
	s := 0
	for v := range l.All() {
		s += v
	}
	return s
}
func Led(a, b []int) int { return led{a, b}.Total() }
func LedF(l led) int     { return l.Total() }
