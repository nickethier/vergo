// Package lists has lists, trees and functions that call themselves, also with
// nodes that code shares or changes.
package lists

type N struct {
	V    int
	Next *N
}
type T struct {
	K    int
	L, R *T
}

func push(n *N, v int) *N { return &N{V: v, Next: n} }
func from(xs []int) *N {
	var n *N
	for _, x := range xs {
		n = push(n, x)
	}
	return n
}
func (n *N) sum() int {
	s := 0
	for i := 1; n != nil; n = n.Next {
		s += n.V * i
		i++
	}
	return s
}
func (n *N) rsum() int {
	if n == nil {
		return 0
	}
	return n.V - 2*n.Next.rsum()
}
func rev(n *N) *N {
	var out *N
	for ; n != nil; n = n.Next {
		out = push(out, n.V)
	}
	return out
}
func app(a, b *N) *N {
	if a == nil {
		return b
	}
	return &N{a.V, app(a.Next, b)}
}
func (t *T) ins(k int) *T {
	switch {
	case t == nil:
		return &T{K: k}
	case k < t.K:
		return &T{t.K, t.L.ins(k), t.R}
	case k > t.K:
		return &T{t.K, t.L, t.R.ins(k)}
	}
	return t
}
func (t *T) flat(xs []int) []int {
	if t == nil {
		return xs
	}
	xs = t.L.flat(xs)
	xs = append(xs, t.K)
	return t.R.flat(xs)
}
func (t *T) sum() int {
	if t == nil {
		return 0
	}
	return t.K + 2*t.L.sum() - t.R.sum()
}

func A1(xs []int) int    { return from(xs).sum() }
func A2(xs []int) int    { return rev(from(xs)).sum()*3 + from(xs).rsum() }
func A3(a, b int) int    { return app(push(push(nil, a), b), push(nil, 7)).sum() }
func A4(a, b, c int) int { var t *T; return t.ins(a).ins(b).ins(c).sum() }
func A5(a, b, c int) int { t := (&T{K: a}).ins(b); u := t.ins(c); return t.sum()*5 + u.sum() }
func A6(a int) int       { n := &N{V: a}; n.V++; m := &N{Next: n}; return m.Next.V }
func A7(a int) int       { n := &N{V: a}; m := &N{Next: n}; k := *n; k.V = 9; return m.Next.V + k.V }
func A8(a int) int {
	n := &N{V: a}
	m := &N{Next: n}
	m.V = 4
	m.Next = nil
	if m.Next == nil {
		return n.V
	}
	return m.V
}
func A9(a int) int { n := &N{V: a}; m := &N{V: 1, Next: n}; m.Next = &N{V: 8}; return m.sum() + n.V }
func A10(a int) int {
	n := N{V: a}
	m := n
	m.V++
	p := &n
	q := &N{Next: p}
	return q.Next.V*10 + m.V
}
func A11(a int) int        { n := N{V: a}; p := &n; n.V = 5; return p.V }
func A12(a int) int        { n := &N{V: a}; p := n; p.V = 5; return n.V }
func (n *N) bump() int     { n.V++; return n.V }
func A13(a int) (int, int) { n := &N{V: a}; return n.V, n.bump() }
func A14(a int) (int, int) { n := &N{V: a}; m := &N{Next: n}; return m.Next.V, n.bump() }
func A15(a int) (int, int) { n := &N{V: a}; m := &N{Next: n}; return m.Next.bump(), n.V }
func A16(a int) int {
	var n *N
	if a > 2 {
		n = &N{V: a}
	}
	return n.V
}
func A17(a int) int  { n := push(nil, a); return n.Next.V }
func A18(a int) bool { n := push(nil, a); return n.Next == nil }
func two(n *N) (int, *N) {
	if n == nil {
		return 0, nil
	}
	return n.V, n.Next
}
func A19(xs []int) int { v, r := two(from(xs)); w, _ := two(r); return v*3 - w }
func A20(xs []int) int {
	n := from(xs)
	for n != nil && n.V > 0 {
		n = n.Next
	}
	if n == nil {
		return -1
	}
	return n.V
}

func Fact(n int8) int8 {
	if n <= 1 {
		return 1
	}
	return n * Fact(n-1)
}
func fib(n int) int {
	if n < 2 {
		return n
	}
	return fib(n-1) + fib(n-2)
}
func B1(n int) int { return fib(n & 15) }
func gcd(a, b int) int {
	if b == 0 {
		return a
	}
	return gcd(b, a%b)
}
func B2(a, b int) int { return gcd(a, b) }
func sum(xs []int) int {
	if len(xs) == 0 {
		return 0
	}
	return xs[0] + 2*sum(xs[1:])
}
func B3(xs []int) int { return sum(xs) }
func ack(m, n int) int {
	if m == 0 {
		return n + 1
	}
	if n == 0 {
		return ack(m-1, 1)
	}
	return ack(m-1, ack(m, n-1))
}
func B4(a, b int) int { return ack(a&1, b&7) }
func str(n uint) string {
	if n < 10 {
		return string(rune('0' + n))
	}
	return str(n/10) + string(rune('0'+n%10))
}
func B5(n uint) string { return str(n) }
func down(n int) int {
	if n == 0 {
		panic("end")
	}
	if n < 0 {
		return 1
	}
	return down(n-3) * 2
}
func B6(n int) int { return down(n & 31) }
func search(xs []int, x int) int {
	if len(xs) == 0 {
		return -1
	}
	m := len(xs) / 2
	if xs[m] == x {
		return m
	}
	if xs[m] < x {
		r := search(xs[m+1:], x)
		if r < 0 {
			return r
		}
		return r + m + 1
	}
	return search(xs[:m], x)
}
func B7(xs []int, x int) int { return search(xs, x) }
func rs(xs, out []int) []int {
	if len(xs) == 0 {
		return out
	}
	return append(rs(xs[1:], out), xs[0])
}
func B8(xs []int) []int { return rs(xs, nil) }
func B9(xs []int) []int { return rs(xs, xs[:0]) }
func B10(xs []int) ([]int, int) {
	ys := rs(xs, make([]int, 0, 8))
	zs := append(ys, 1)
	ws := append(ys, 2)
	return ws, zs[len(zs)-1]
}
func C1(a, b, c int) []int { var t *T; return t.ins(a).ins(b).ins(c).flat(nil) }
func C2(a int) (r int)     { n := &N{V: a}; defer func() { r = n.V }(); n.V = 6; return 1 }
func C3(a int) int {
	n := &N{V: a}
	f := func() int { return n.V }
	n = &N{V: 8, Next: n}
	return f() + n.Next.V
}
func C4(a int) int { n := &N{V: a}; f := func() { n.V = 3 }; m := &N{Next: n}; f(); return m.Next.V }
func C5(a int) int { ns := []*N{{V: a}, {V: 2}}; ns[0].Next = ns[1]; ns[1].V = 9; return ns[0].Next.V }
func C6(a int) int { ns := []N{{V: a}, {V: 2}}; m := &N{Next: &ns[0]}; ns[0].V = 9; return m.Next.V }
func C7(a int) int {
	ns := []N{{V: a}, {V: 2}}
	m := N{Next: &ns[0]}
	ns = append(ns[:0], N{V: 5})
	return m.Next.V + ns[0].V
}
func C8(a int) int { m := map[int]*N{1: {V: a}}; m[1].V++; return m[1].V }
func C9(a int) int {
	x := &N{V: a}
	y := &N{V: 2}
	if a > 0 {
		x, y = y, x
	}
	x.V = 7
	return y.V*2 + x.V
}
func C10(a int) int {
	x := &N{V: a}
	y := x
	if a > 0 {
		y = &N{V: 1}
	}
	z := &N{Next: y}
	x.V = 7
	return z.Next.V
}
