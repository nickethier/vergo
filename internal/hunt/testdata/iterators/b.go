package x

import (
	"iter"
	"maps"
	"slices"
	"strings"
)

type bag struct {
	xs []int
	n  int
}

func (b bag) All() iter.Seq[int] {
	return func(yield func(int) bool) {
		for _, x := range b.xs {
			if !yield(x + b.n) {
				return
			}
		}
	}
}
func (b *bag) Ptr() iter.Seq[int] {
	return func(yield func(int) bool) {
		for i := 0; i < len(b.xs); i++ {
			if !yield(b.xs[i] + b.n) {
				return
			}
		}
	}
}
func CopyRecv(xs []int, n int) int {
	b := bag{xs, n}
	t := 0
	for x := range b.All() {
		b.n += 10
		b.xs = nil
		t = t*3 + x
	}
	return t + b.n
}
func PtrRecv(xs []int, n int) int {
	b := &bag{xs, n}
	t := 0
	for x := range b.Ptr() {
		b.n += 10
		t = t*3 + x
	}
	return t + b.n
}
func PtrShrink(xs []int) int {
	b := &bag{xs: xs}
	t := 0
	for x := range b.Ptr() {
		if len(b.xs) > 1 {
			b.xs = b.xs[:len(b.xs)-1]
		}
		t = t*3 + x
	}
	return t
}
func cleanup(n int, log *int) iter.Seq[int] {
	return func(yield func(int) bool) {
		for i := range n {
			if !yield(i) {
				break
			}
		}
		*log += 100
	}
}
func Cleanup(n int) int { // break must run the cleanup
	log := 0
	for i := range cleanup(n&7, &log) {
		if i == 2 {
			break
		}
		log++
	}
	return log
}
func CleanupReturn(n int) (log int) {
	for i := range cleanup(n&7, &log) {
		if i == 2 {
			return 5
		}
	}
	return log
}
func concat(seqs ...iter.Seq[int]) iter.Seq[int] {
	return func(yield func(int) bool) {
		for _, seq := range seqs {
			for x := range seq {
				if !yield(x) {
					return
				}
			}
		}
	}
}
func Concat(n, m int) int {
	t := 0
	for x := range concat(upto(n), upto(m), slices.Values([]int{n, m})) {
		if x == 6 {
			return t
		}
		t = t*2 + x
	}
	return -t
}
func pass(n int) iter.Seq[int] {
	return func(yield func(int) bool) { upto(n)(yield) }
}
func Pass(n int) int {
	t := 0
	for x := range pass(n) {
		t += x
		if x == 3 {
			break
		}
	}
	return t
}
func take(seq iter.Seq[int], n int) iter.Seq[int] {
	return func(yield func(int) bool) {
		if n <= 0 {
			return
		}
		i := 0
		for x := range seq {
			if !yield(x) {
				return
			}
			i++
			if i >= n {
				return
			}
		}
	}
}
func Take(n, k int) int {
	t := 1
	for x := range take(upto(n), k) {
		if x == 4 {
			break
		}
		t = t*2 + x
	}
	return t
}
func cases(n int) iter.Seq2[string, int] {
	return func(yield func(string, int) bool) {
	loop:
		for i := range n & 15 {
			switch {
			case i%3 == 0:
				if !yield("fizz", i) {
					return
				}
				continue
			case i == 11:
				break loop
			case i%2 == 0:
				break
			default:
				if !yield("", i) {
					return
				}
			}
		}
	}
}
func Cases(n int) (string, int) {
	s, t := "", 0
loop:
	for k, v := range cases(n) {
		switch {
		case v == 9:
			break loop
		case k == "":
			continue loop
		case v == 3:
			break
		}
		s += k
		t += v
	}
	return s, t
}
func NamedResults(xs []int) (n int, err string) {
	for i, x := range slices.All(xs) {
		n += x
		if x < 0 {
			err = "bad"
			return
		}
		if i == 2 {
			return n * 2, "two"
		}
	}
	return
}
func Panics(xs []int, k int) int {
	t := 0
	for x := range slices.Values(xs) {
		t += k / x
	}
	return t
}
func Deferred(xs []int) (t int) {
	for x := range slices.Values(xs) {
		defer func() { t = t*2 + x }()
	}
	return 1
}
func Shadow(n int) int {
	x, i, yield := 1, 2, 3
	for v := range upto(n) {
		x := v + x
		i += x + yield
	}
	return x + i
}
func side(p *int) int { *p++; return *p }
func Eval(n int) int {
	k := n & 3
	t := 0
	for v := range upto(side(&k)) {
		k++
		t += v * k
	}
	return t*10 + k
}
func Later(n int) int {
	k := n & 3
	seq := upto(k)
	k = 7
	t := 0
	for v := range seq {
		t += v + k
	}
	return t
}
func Ref(n int) int {
	k := n & 3
	seq := func(yield func(int) bool) {
		for i := range k {
			if !yield(i) {
				return
			}
		}
	}
	k = 5
	t := 0
	for v := range seq {
		k--
		t = t*2 + v + k
	}
	return t
}
func KeyOrder(xs []int) (int, int) {
	m := map[int]int{}
	n := 0
	next := func() int { n++; return n }
	put := func(x int) { m[next()] = next() + x }
	for _, x := range xs {
		put(x)
	}
	return m[1], m[3]
}
func Both(xs []int) (int, int) {
	m := map[int]int{}
	add := func(k int) bool { _, ok := m[k]; m[k]++; return ok }
	d := 0
	for _, x := range xs {
		if add(x) || add(x+1) && add(x) {
			d++
		}
	}
	return d, len(m)
}
func Cond(x int) int {
	m := map[int]int{}
	add := func(k int) int { m[k]++; return m[k] }
	if x > 0 && add(x) == 1 {
		return add(x) + len(m)
	}
	for i := 0; add(0) < 4; i++ {
		x += i
	}
	return x + m[0]
}
func Read(x int) int {
	m := map[int]int{}
	add := func(k int) int { m[k] += 2; return len(m) }
	r := m[x] + add(x)
	return r + m[x]
}
func Alias(x int) int {
	m := map[int]int{}
	k := m
	add := func(i int) { m[i]++ }
	add(x)
	return k[x]
}
func Handed(xs []string) map[string][]int {
	out := map[string][]int{}
	for i, s := range xs {
		note(out, func(k string) string { return strings.ToUpper(k) })(s, i)
	}
	return out
}
func note(m map[string][]int, f func(string) string) func(string, int) {
	return func(k string, i int) { m[f(k)] = append(m[f(k)], i) }
}
func Collected(xs []int) int {
	m := maps.Collect(slices.All(xs))
	return len(m) + m[1]
}
func Twice(xs []int) int {
	seq := slices.Values(xs)
	t := 0
	for a := range seq {
		for b := range seq {
			if a == b {
				break
			}
			t++
		}
	}
	return t
}
func Goto(n int) int {
	for v := range upto(n) {
		if v == 2 {
			goto done
		}
	}
	return 1
done:
	return 2
}
func forever(yield func(int) bool) {
	for i := 0; yield(i); i++ {
	}
}
func Forever(n int) int {
	t := 0
	for i := range forever {
		if i > n&7 {
			break
		}
		t += i
	}
	return t
}
func Func(xs []int) int {
	i := slices.IndexFunc(xs, func(x int) bool {
		for v := range upto(x) {
			if v == 3 {
				return true
			}
		}
		return false
	})
	return i
}
func fib(yield func(int) bool) {
	a, b := 0, 1
	for {
		if !yield(a) {
			return
		}
		a, b = b, a+b
	}
}
func Fib(n int) int {
	t := 0
	for a := range fib {
		if a > n&31 {
			return t
		}
		t += a
	}
	return -1
}
func Assign(n int) (int, int) {
	var v int
	var p bag
	for v = range upto(n) {
		p.n += v
	}
	return v, p.n
}
