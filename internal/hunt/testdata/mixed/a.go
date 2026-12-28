package x

import (
	"bytes"
	"errors"
	"fmt"
	"io"
	"iter"
	"slices"
	"strings"
)

type Pt struct{ A, B int }
type It struct {
	K    string
	V    int
	Meta any
}
type Bx struct {
	Xs  []int
	N   int
	By  map[string]int
	Log any
	Its []It
	P   Pt
}

func (b *Bx) push(x int) int { b.Xs = append(b.Xs, x); b.N++; return b.N }
func (b *Bx) reset()         { *b = Bx{N: b.N} }
func (b *Bx) swapWith(c *Bx) { b.Xs, c.Xs = c.Xs, b.Xs }
func (b *Bx) add(k string) *Bx {
	if b.By == nil {
		b.By = map[string]int{}
	}
	b.By[k]++
	b.N += b.By[k]
	return b
}
func (b *Bx) put(t It) (int, error) {
	for i := range b.Its {
		if b.Its[i].K == t.K {
			b.Its[i] = t
			return i, errDup
		}
	}
	b.Its = append(b.Its, t)
	return len(b.Its) - 1, nil
}
func (b *Bx) vals() iter.Seq2[int, *It] {
	return func(yield func(int, *It) bool) {
		for i := range b.Its {
			if !yield(i, &b.Its[i]) {
				return
			}
		}
	}
}
func (b *Bx) keys(yield func(string) bool) {
	for _, t := range b.Its {
		if !yield(t.K) {
			return
		}
	}
}

var errDup = errors.New("dup")

type Tok struct {
	kind int
	val  int
}
type Lx struct {
	r     *strings.Reader
	cur   Tok
	buf   []Tok
	err   error
	depth int
}

func newLx(s string) *Lx { l := &Lx{r: strings.NewReader(s)}; l.next(); return l }
func (l *Lx) next() Tok {
	old := l.cur
	c, err := l.r.ReadByte()
	if err != nil {
		l.cur = Tok{}
		if err != io.EOF {
			l.err = err
		}
		return old
	}
	switch {
	case c >= '0' && c <= '9':
		l.cur = Tok{1, int(c - '0')}
	default:
		l.cur = Tok{2, int(c)}
	}
	return old
}
func (l *Lx) expr() int {
	v := l.next().val
	for l.cur.kind == 2 && l.cur.val == '+' {
		l.next()
		v += l.next().val
	}
	return v
}

func A1(x int) int { b := &Bx{}; b.push(x); b.reset(); b.push(2); return b.N*10 + len(b.Xs) }
func A2(x int) int {
	b, c := &Bx{}, &Bx{}
	b.push(x)
	b.swapWith(c)
	b.push(1)
	return len(b.Xs)*10 + len(c.Xs)
}
func A3(k string) int { b := &Bx{}; return b.add(k).add("a").add(k).N*10 + len(b.By) }
func A4(k string) int {
	b := &Bx{}
	b.put(It{K: k, V: 1})
	i, err := b.put(It{K: "a", V: 2, Meta: k})
	if err == errDup {
		return b.Its[i].V + 100
	}
	return i
}
func A5(ks []string) int {
	b := &Bx{}
	for i, k := range ks {
		if _, err := b.put(It{K: k, V: i}); errors.Is(err, errDup) {
			b.N++
		}
	}
	n := b.N
	for _, t := range b.Its {
		n = n*3 + t.V
	}
	return n
}
func A6(ks []string) int {
	b := &Bx{}
	for i, k := range ks {
		b.put(It{K: k, V: i})
	}
	for i, t := range b.vals() {
		t.V += i
	}
	n := 0
	for _, t := range b.Its {
		n = n*3 + t.V
	}
	return n
}
func A7(ks []string) string {
	b := &Bx{}
	for _, k := range ks {
		b.put(It{K: k})
	}
	s := ""
	for k := range b.keys {
		s = k + s
		if len(s) > 4 {
			break
		}
	}
	return s
}
func A8(s string) int        { return newLx(s).expr() }
func A9(s string) (int, int) { l := newLx(s); return l.cur.val, l.next().val }
func A10(s string) int {
	l := newLx(s)
	a := l.next()
	b := l.next()
	return a.val*1000 + b.val + l.cur.val
}
func A11(s string) int {
	l := newLx(s)
	n := 0
	for l.cur.kind != 0 {
		l.buf = append(l.buf, l.next())
		n = n*2 + len(l.buf) + l.buf[len(l.buf)-1].val
	}
	return n
}
func A12(s string) (n int) {
	for i := range 3 {
		l := newLx(s)
		for range i {
			l.next()
		}
		n = n*7 + l.cur.val
	}
	return n
}
func A13(s string) int { l := newLx(s); m := *l; l.next(); return m.cur.val*300 + l.cur.val }
func A14(b []byte) int {
	r := bytes.NewReader(b)
	type w struct {
		r *bytes.Reader
		n int
	}
	x := w{r: r}
	c, err := x.r.ReadByte()
	if err != nil {
		return r.Len() - 1
	}
	x.n += int(c)
	return x.n*10 + r.Len()
}
func A15(b []byte) int {
	r := bytes.NewReader(b)
	n := 0
	for r.Len() > 0 {
		c, _ := r.ReadByte()
		if c == 'a' {
			r.UnreadByte()
			break
		}
		n += int(c)
	}
	return n*10 + r.Len()
}
func A16(b []byte) int {
	r := bytes.NewReader(b)
	d := func() (int, error) {
		c, err := r.ReadByte()
		if err != nil {
			return 0, fmt.Errorf("d: %w", err)
		}
		return int(c), nil
	}
	a, e1 := d()
	c, e2 := d()
	if errors.Is(e1, io.EOF) {
		return -1
	}
	if errors.Is(e2, io.EOF) {
		return -2
	}
	return a*300 + c
}
func A17(xs []int) int {
	b := Bx{}
	for _, x := range xs {
		c := b
		c.push(x)
		if x > 1 {
			b = c
		}
	}
	n := b.N
	for _, x := range b.Xs {
		n = n*3 + x
	}
	return n
}
func A18(xs []int) int {
	var bs []Bx
	for _, x := range xs {
		b := Bx{N: x}
		bs = append(bs, b)
		b.N = 9
		bs[len(bs)-1].N++
	}
	n := 0
	for _, b := range bs {
		n = n*3 + b.N
	}
	return n
}
func A19(xs []int) int {
	bs := map[int]Pt{}
	for i, x := range xs {
		p := bs[x]
		p.A++
		p.B = i
		bs[x] = p
	}
	n := 0
	for _, x := range xs {
		n = n*3 + bs[x].A + bs[x].B
	}
	return n
}
func A20(xs []int) int {
	n := 0
	for i := 0; i < len(xs); i++ {
		p := &Pt{xs[i], i}
		q := p
		for p.A > 0 && p.B < 4 {
			p.A--
			q.B++
		}
		n = n*3 + p.B
	}
	return n
}
func A21(xs []int) int {
	p := &Pt{}
	for _, x := range xs {
		if x == 2 {
			p = &Pt{B: p.A}
			continue
		}
		p.A += x
	}
	return p.A*10 + p.B
}
func A22(xs []int) int {
	p, q := &Pt{1, 2}, &Pt{3, 4}
	for _, x := range xs {
		p, q = q, p
		p.A += x
	}
	return p.A*100 + q.A
}
func A23(x int) int {
	p := &Pt{x, 2}
	f := func() { p = &Pt{p.B, p.A} }
	f()
	p.A++
	f()
	return p.A*10 + p.B
}
func A24(x int) int {
	p := Pt{x, 2}
	q := &p
	r := &q
	(*r).A = 5
	*r = &Pt{7, 7}
	q.A++
	return p.A*10 + q.A
}
func A25(x int) int { xs := []int{x, 2, 3}; p := &xs[1]; xs = append(xs, 4); *p = 9; return xs[1] }
func A26(x int) int {
	xs := make([]int, 2, 5)
	xs[1] = x
	p := &xs[1]
	xs = append(xs, 4)
	*p = 9
	return xs[1]
}
func A27(x int) int {
	a := [2]Pt{{x, 1}, {2, 2}}
	for i := range a {
		a[i].A += a[0].A
	}
	b := a
	b[1].B = 0
	return a[1].A*10 + a[1].B + b[1].B
}
func A28(xs []int) []int {
	ys := xs
	ys = append(ys, 1)
	zs := append(ys, 2)
	ws := append(ys, 3)
	return append(zs[len(zs)-1:], ws...)
}
func A29(xs []int) []int {
	ys := slices.Clone(xs)
	for i := range ys {
		ys[i], ys[len(ys)-1-i] = ys[len(ys)-1-i], ys[i]
	}
	return ys
}
func A30(xs []int) []int {
	ys := slices.Clone(xs)
	j := 0
	for _, y := range ys {
		if y > 1 {
			ys[j] = y
			j++
		}
	}
	return ys[:j]
}
func A31(xs []int) []int {
	var ys []int
	for i, x := range xs {
		ys = append(ys, x)
		ys[i/2] += i
	}
	return ys
}
func A32(s string) []string {
	var out []string
	cur := ""
	for _, r := range s {
		if r == ',' {
			out = append(out, cur)
			cur = ""
		} else {
			cur += string(r)
		}
	}
	return append(out, cur)
}
func A33(s string) string {
	b := []byte(s)
	t := string(b)
	if len(b) > 0 {
		b[0] = 'z'
	}
	return t + string(b)
}
func A34(x int) int { i := 0; xs := []int{1, 2, 3}; i, xs[i] = 2, x; return xs[0]*10 + i }
func A35(x int) int { i := 0; xs := []int{x, 2, 0}; xs[i], i = i+5, xs[i]&1; return xs[0]*10 + i }
func A36(x int) int { b := Bx{Xs: []int{x, 1}}; b.Xs[0], b.Xs = 7, []int{b.Xs[0]}; return b.Xs[0] }
func A37(x int) int {
	m := map[string]int{"a": x}
	m["a"], m["b"] = m["b"], m["a"]
	return m["a"]*10 + m["b"]
}
func A38(x int) (n int) {
	defer func() { n *= 2 }()
	b := &Bx{}
	defer func() { n += b.N }()
	b.push(x)
	return b.push(1) + 10
}
func A39(x int) (p Pt)  { defer p.set(3); p.A = x; return Pt{p.A + 1, 2} }
func (p *Pt) set(x int) { p.B = x }
func A40(x int) (p Pt)  { defer func(q Pt) { p.B = q.A }(p); p.A = x; return }
