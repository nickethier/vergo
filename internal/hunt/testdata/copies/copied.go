// Package copies has structs that share a list after a copy, and lists that are
// replaced and changed before a call gets them. Models of 28 of these functions
// were wrong before v0.5.0.
package copies

import "slices"

type box struct {
	Xs []int
	N  int
	M  map[string]int
	A  [2]int
}
type outer struct {
	B  box
	Bs []box
	P  *box
}
type wrap struct {
	box
	k int
}
type gen[T any] struct {
	Xs []T
	N  int
}

func mk(x int) *box          { return &box{Xs: []int{x, 1, 2}, N: x, M: map[string]int{"a": x}} }
func mkv(x int) box          { return box{Xs: []int{x, 1, 2}, N: x, M: map[string]int{"a": x}} }
func mko(x int) outer        { return outer{B: mkv(x), Bs: []box{mkv(x), mkv(1)}} }
func mkop(x int) *outer      { return &outer{B: mkv(x)} }
func mkg(x int) gen[int]     { return gen[int]{Xs: []int{x, 1, 2}, N: x} }
func mkw(x int) wrap         { return wrap{mkv(x), 2} }
func mke(x int) (box, error) { return mkv(x), nil }
func same(b box) box         { return b }
func samep(b *box) *box      { return b }
func (b box) list() []int    { return b.Xs }
func (b box) copied() box    { c := b; return c }
func (b *box) deref() box    { return *b }
func (b box) fill(x int) {
	for i := range b.Xs {
		b.Xs[i] = x
	}
}
func fill(xs []int, x int) {
	for i := range xs {
		xs[i] = x
	}
}
func sum(xs []int, f func(int) int) (t int) {
	for _, x := range xs {
		t += f(x)
	}
	return
}
func each(xs []int, f func(int) bool) {
	for _, x := range xs {
		if !f(x) {
			return
		}
	}
}
func sumb(b box, f func(int) int) (t int) {
	for _, x := range b.Xs {
		t += f(x)
	}
	return t + b.N
}
func summ(m map[string]int, f func(int) int) (t int) { return f(m["a"])*3 + f(m["b"]) }
func suma(a [3]int, f func(int) int) (t int) {
	for _, x := range a {
		t = t*2 + f(x)
	}
	return
}

func L1(x int) int {
	p := mkv(1)
	q := p
	for i := 0; i < 3; i++ {
		q.Xs[i] = x
	}
	return p.Xs[1]
}
func L2(x int) int {
	p := mkv(1)
	q := p
	for i := range q.Xs {
		q.Xs[i] += x
		if i > 0 {
			break
		}
	}
	return p.Xs[1]*3 + p.Xs[2]
}
func L3(x int) int {
	p := mkv(1)
	q := p
	ys := q.Xs
	for i := range ys {
		ys[i] = x
	}
	return p.Xs[1]
}
func L4(x int) int {
	p := mkv(1)
	ys := p.Xs
	q := p
	for i := range q.Xs {
		q.Xs[i] = x
	}
	return ys[1]
}
func L5(x int) int {
	p := mkv(1)
	var q box
	q = p
	for i := range q.Xs {
		q.Xs[i] = x
	}
	return p.Xs[1]
}
func L6(x int) int {
	p := mkv(1)
	q := same(p)
	for i := range q.Xs {
		q.Xs[i] = x
	}
	return p.Xs[1]
}
func L7(x int) int {
	p := mkv(1)
	q := p.copied()
	for i := range q.Xs {
		q.Xs[i] = x
	}
	return p.Xs[1]
}
func L8(x int) int {
	p := mk(1)
	q := p.deref()
	for i := range q.Xs {
		q.Xs[i] = x
	}
	return p.Xs[1]
}
func L9(x int) int {
	p := mk(1)
	q := samep(p)
	for i := range q.Xs {
		q.Xs[i] = x
	}
	return p.Xs[1]
}
func L10(x int) int {
	p := mk(1)
	q := *p
	for i := range 3 {
		p.Xs[i] += q.Xs[(i+1)%3] + x
	}
	return p.Xs[1]*3 + q.Xs[2]
}
func L11(x int) int {
	p := mk(1)
	q := *p
	for range 2 {
		q.M["a"] += x
		q.M["b"]++
	}
	return p.M["a"]*3 + p.M["b"]
}
func L12(x int) int {
	p := mkv(1)
	q := p
	for i := range 2 {
		q.A[i] = x
	}
	return p.A[1]*3 + q.A[1]
}
func L13(x int) int {
	w := mkw(1)
	b := w.box
	for i := range b.Xs {
		b.Xs[i] = x
	}
	return w.Xs[1]
}
func L14(x int) int {
	w := mkw(1)
	v := w
	for i := range v.Xs {
		v.Xs[i] = x
		v.N++
	}
	return w.Xs[1]*3 + w.N + v.N
}
func L15(x int) int {
	g := mkg(1)
	h := g
	for i := range h.Xs {
		h.Xs[i] = x
	}
	return g.Xs[1]
}
func L16(x int) int {
	b, err := mke(1)
	if err != nil {
		return 0
	}
	c := b
	for i := range c.Xs {
		c.Xs[i] = x
	}
	return b.Xs[1]
}
func L17(x int) int {
	p := mkv(1)
	if x > 3 {
		q := p
		for i := range q.Xs {
			q.Xs[i] = x
		}
	}
	return p.Xs[1]
}
func L18(x int) int {
	p, r := mkv(1), mkv(2)
	q := p
	if x > 3 {
		q = r
	}
	for i := range q.Xs {
		q.Xs[i] = x
	}
	return p.Xs[1]*3 + r.Xs[1]
}
func L19(x int) int {
	p := mkv(1)
	q := box{Xs: p.Xs, N: 3}
	for i := range q.Xs {
		q.Xs[i] = x
	}
	return p.Xs[1]
}
func L20(x int) int {
	p := mkv(1)
	q := box{Xs: p.Xs[:2], N: 3}
	for i := range q.Xs {
		q.Xs[i] = x
	}
	return p.Xs[1]*3 + p.Xs[2]
}
func L21(x int) int {
	o := mko(1)
	p := &o.B
	for i := range p.Xs {
		p.Xs[i] = x
	}
	return o.B.Xs[1]
}
func L22(x int) int {
	o := mkop(1)
	b := o.B
	for i := range b.Xs {
		b.Xs[i] = x
	}
	return o.B.Xs[1]
}
func L23(x int) int {
	o := mko(1)
	o.Bs[1] = o.B
	b := o.Bs[1]
	for i := range b.Xs {
		b.Xs[i] = x
	}
	return o.B.Xs[1]
}
func L24(x int) int {
	o := mko(1)
	for i := range o.Bs {
		b := o.Bs[i]
		for j := range b.Xs {
			b.Xs[j] = x + j
		}
	}
	return o.Bs[0].Xs[1]*3 + o.Bs[1].Xs[2]
}
func L25(x int) int {
	o := mko(1)
	for _, b := range o.Bs {
		b.Xs[1] = x
		b.N = 5
	}
	return o.Bs[0].Xs[1]*3 + o.Bs[1].N
}
func L26(x int) int {
	bs := []box{mkv(1), mkv(2)}
	c := bs[0]
	for i := range c.Xs {
		c.Xs[i] = x
	}
	return bs[0].Xs[1]
}
func L27(x int) int {
	m := map[string]box{"a": mkv(1)}
	c := m["a"]
	for i := range c.Xs {
		c.Xs[i] = x
	}
	return m["a"].Xs[1]
}
func L28(x int) int {
	p := mkv(1)
	q := p
	f := func() {
		for i := range q.Xs {
			q.Xs[i] = x
		}
	}
	f()
	return p.Xs[1]
}
func L29(x int) int { p := mkv(1); q := p; q.fill(x); return p.Xs[1]*3 + q.Xs[2] }
func L30(x int) int {
	p := mkv(1)
	q := p
	i := 0
	for q.Xs[i] != x && i < 2 {
		q.Xs[i] = x
		i++
	}
	return p.Xs[0]*3 + p.Xs[1]
}
func L31(x int) int {
	p := mkv(1)
	q := p
	for i := range q.Xs {
		q.Xs[i] = x
	}
	q.Xs = append(q.Xs, 4)
	q.Xs[0] = 9
	return p.Xs[0]*3 + p.Xs[1]
}
func L32(x int) int {
	p := mkv(3)
	q := p
	for range 2 {
		slices.Reverse(q.Xs)
		q.Xs[0] += x
	}
	return p.Xs[0]*3 + p.Xs[2]
}
func L33(x int) int {
	p := mkv(3)
	q := p
	for i := range 2 {
		q.Xs, p.Xs = p.Xs, q.Xs
		q.Xs[i] = x
	}
	return p.Xs[0]*3 + p.Xs[1]
}
func L34(x int) int {
	p := mkv(3)
	for i := range 3 {
		q := p
		q.Xs[i] = x
		q.N++
	}
	return p.Xs[0]*3 + p.Xs[1] + p.N
}
func L35(x int) int {
	p := mk(3)
	for i := range 3 {
		q := *p
		q.Xs[i] = x
		p.N += q.N
	}
	return p.Xs[0]*3 + p.Xs[1] + p.N
}
func L36(x int) int {
	xs := mkv(1).Xs
	ys := xs
	for i := range ys {
		ys[i] = x
	}
	return xs[1]
}
func L37(x int) int {
	xs := mkv(1).list()
	ys := xs[1:]
	for i := range ys {
		ys[i] = x
	}
	return xs[1]*3 + xs[0]
}
func L38(x int) int {
	p := mkv(1)
	q := p
	q.Xs = slices.Clone(p.Xs)
	for i := range q.Xs {
		q.Xs[i] = x
	}
	return p.Xs[1]
}
func L39(b box, x int) int {
	if len(b.Xs) < 2 {
		return 0
	}
	q := b
	r := q
	for i := range r.Xs {
		r.Xs[i] = x
	}
	b.N++
	return b.Xs[1]*3 + q.N
}
func L40(b *box, x int) int {
	if b == nil || len(b.Xs) < 2 {
		return 0
	}
	q := *b
	for i := range b.Xs {
		b.Xs[i] = x
	}
	return q.Xs[1]
}
func L41(o outer, x int) int {
	if len(o.B.Xs) < 2 {
		return 0
	}
	q := o.B
	for i := range q.Xs {
		q.Xs[i] = x
	}
	return o.B.Xs[1]
}
func L42(bs []box, x int) int {
	if len(bs) < 1 || len(bs[0].Xs) < 2 {
		return 0
	}
	q := bs[0]
	for i := range q.Xs {
		q.Xs[i] = x
	}
	return bs[0].Xs[1]
}
