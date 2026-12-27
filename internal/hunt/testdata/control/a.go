// Package x has accepted functions whose models agree with Go.
package x

import (
	"cmp"
	"errors"
	"fmt"
	"strconv"
)

type aCn struct {
	n  int
	xs []int
}

func (c *aCn) inc() int { c.n++; return c.n }

func (c aCn) get() int { return c.n }

func (c *aCn) set(v int) *aCn { c.n = v; return c }

func AE3(a int) int {
	c := aCn{n: a}
	xs := [3]int{1, 2, 3}
	xs[c.inc()&1] += c.inc()
	return xs[0]*100 + xs[1]*10 + c.n
}

func AE5(a int, b int) (int, bool) {
	c := aCn{n: a}
	ok := a > b && c.inc() > 3 || c.inc() < b
	return c.n, ok
}

func AE8(i int) (int, int) {
	a := []int{1, 2, 3, 0}
	i &= 1
	a[i], i = i+5, a[i]
	return i, a[0]*1000 + a[1]*100 + a[2]
}

func AE9(i int) int {
	a := []int{1, 2, 3, 0}
	i &= 3
	a[a[i]], a[i] = a[i], a[a[i]]
	return a[0]*1000 + a[1]*100 + a[2]*10 + a[3]
}

func AS1(a int) (r int) {
	switch {
	case a > 5:
		r++
		fallthrough
	case a > 100:
		r += 10
	case a < 0:
		r = -1
	default:
		r = 3
	}
	return
}

func AS3(a, b int) (r int) {
	switch a {
	case b:
		return 1
	case b + 1, b * 2:
		return 2
	case 10 / b:
		return 3
	}
	return 4
}

func AS4(a int) (r int) {
	c := aCn{n: a}
	switch c.inc() {
	case c.inc() - 1:
		r = 1
	case c.inc():
		r = 2
	}
	return r*100 + c.n
}

func AL1(xs []int) (r int) {
outer:
	for i, x := range xs {
		for j := range x & 7 {
			if j == 3 {
				continue outer
			}
			if i+j > 6 {
				break outer
			}
			r = r*2 + j
		}
		r++
	}
	return
}

func bTw(f func(int) int, x int) int { return f(f(x)) }

func bMp(xs []int, f func(int) int) []int {
	var out []int
	for _, x := range xs {
		out = append(out, f(x))
	}
	return out
}

func BF2(a, b int) int {
	c := a
	f := func(x int) int { c += x; return c }
	r := bTw(f, b)
	return r*10 + c
}

func BF3(xs []int, a int) (int, []int) {
	n := a
	ys := bMp(xs, func(x int) int { n++; return x + n })
	return n, ys
}

type BP struct{ x, y int }

func (p BP) add(k int) int { return p.x + p.y*k }

func (p *BP) inc(k int) int { p.x += k; return p.x }

func BF9(a, b int) int { p := BP{a, b}; f := p.inc; p.x = 100; r := f(2); return r + p.x }

type bOpt func(*BP)

func bWithY(y int) bOpt { return func(p *BP) { p.y = y * p.x } }

func bNewP(os ...bOpt) BP {
	p := BP{1, 2}
	for _, o := range os {
		o(&p)
	}
	return p
}

func BF19(a, b int) (int, int) { p := bNewP(); q := bNewP(bWithY(a)); return p.x + p.y, q.y }

type bMe struct{ c int }

func (m *bMe) Error() string { return "me" + strconv.Itoa(m.c) }

func bTn(a int) error {
	var p *bMe
	if a > 5 {
		p = &bMe{a}
	}
	return p
}

func BX12(a int) bool { return bTn(a) == nil }

func BX14(a int) (r int) {
	if e := bTn(a); e != nil {
		r = 1
		if e.(*bMe) == nil {
			r = 2
		}
	}
	return
}

type CP struct{ x, y int }

func (p CP) add(k int) int { return p.x + p.y*k }

func (p *CP) inc(k int) int { p.x += k; return p.x }

func (p CP) app(f func(int) int) int { return f(p.x) + p.y }

func (p *CP) appp(f func(int) int) int { r := f(p.x); return r*2 + p.x }

func cWrap(f func(int) int) func(int) int { return func(x int) int { return f(x) + 1 } }

func cAdder(n int) func(int) int { return func(x int) int { return x + n } }

func CA5(a, b int) int { p := CP{a, 1}; f := cWrap(p.add); p.x = b; return f(1) }

func cLn2(fs ...func(int) int) int {
	if len(fs) > 1 {
		return 7
	}
	return 8
}

func CB12(a, b int) int { return cLn2(cAdder(a / b)) }

func CC10(a int) int {
	x := a
	f := func() bool { x++; return true }
	if x > 3 && f() && x > 5 {
		return 1
	}
	return x
}

func CC19(a int) int {
	x := 1
	f := func(v int) int { x = v; return x }
	switch x {
	case f(2):
		return 1
	case f(1):
		return 2
	}
	return x
}

func CC20(a int) int {
	x := a
	f := func() int { x++; return x }
	for i := range f() & 7 {
		x += i
		f()
	}
	return x
}

func CC21(a int) int {
	x := a & 3
	f := func() int { x++; return x }
	r := 0
	for f() < 10 {
		r += x
		if r > 20 {
			break
		}
	}
	return r*100 + x
}

type eVe struct{ c int }

func (m eVe) Error() string { return "ve" }

type ePe struct{ c int }

func (m *ePe) Error() string { return "pe" }

var EV1 error = eVe{1}

var EP1 error = &ePe{1}

var EP2 = EP1

var EP3 error = &ePe{1}

var EEA = errors.New("a")

var EE2 = fmt.Errorf("q %w %w", EV1, EP1)

func EA9() bool { return EP1 == EP2 && EP2 != EP3 }

func EA12() bool { return errors.Is(EE2, EP2) }

func EB8(a int) bool { return errors.Is(fmt.Errorf("%z %w", 5, EEA), EEA) }

func EB13(a int) bool {
	var e error
	if a > 3 {
		e = EEA
	}
	return errors.Is(fmt.Errorf("%w", e), EEA)
}

func EB18(s string) bool { _, e := strconv.ParseInt(s, 10, 8); return errors.Is(e, strconv.ErrRange) }

type gSh interface {
	A() int
	is()
}

type gM struct{}

func (gM) is() {}

type gSq struct {
	gM
	s int
}

func (q gSq) A() int { return q.s * q.s }

type gRe struct {
	gM
	w, h int
}

func (r *gRe) A() int { return r.w * r.h }

type gDt struct{ gM }

func (*gDt) A() int { return 3 }

type gNn int

func (n gNn) A() int { return int(n) + 1 }

func (n gNn) is() {}

func gMk(k, a, b int) gSh {
	switch k & 7 {
	case 0:
		return gSq{s: a}
	case 1:
		return &gSq{s: a}
	case 2:
		return &gRe{w: a, h: b}
	case 3:
		return &gDt{}
	case 4:
		return gNn(a)
	case 6:
		return (*gRe)(nil)
	}
	return nil
}

func GA3(k, a, b int) int {
	switch s := gMk(k, a, b).(type) {
	case nil:
		return 1
	case gSq, *gSq:
		return s.A()
	case *gRe:
		if s == nil {
			return 2
		}
		return s.w
	case gNn:
		return int(s)
	default:
		return s.A() + 100
	}
}

type gBx struct {
	in gSh
	k  int
}

func GA9(k, a, b int) int {
	x := gBx{gMk(k, a, b), a}
	y := x
	y.in = gNn(9)
	return x.in.A()*10 + y.in.A()
}

func GD2(k, a, b int) int {
	s := gMk(k, a, b)
	if _, ok := s.(gNn); ok {
		return 5
	}
	if _, ok := s.(gSq); ok {
		return 6
	}
	return s.A()
}

func gBig(a gSh, b gSh) gSh {
	if a.A() > b.A() {
		return a
	}
	return b
}

func GD7(k, a, b int) int { x := gBig(gMk(k, a, b), gMk(k+1, b, a)); return x.A() }

func gUn(x any) int {
	switch v := x.(type) {
	case nil:
		return 0
	case int:
		return v
	case int8, int16:
		_ = v
		return 2
	case string:
		return len(v) + 10
	case []int:
		return len(v) + 20
	case gSq:
		return v.s
	case *gSq:
		if v == nil {
			return 40
		}
		return v.s + 1
	case gNn:
		return int(v) + 50
	case bool:
		if v {
			return 61
		}
		return 60
	case float64:
		return 70
	case [2]int:
		return v[1]
	}
	return 99
}

func GB4(a int) int { return gUn(gSq{s: a})*2 + gUn(&gSq{s: a}) + gUn((*gSq)(nil)) }

func GB16(a, b int) int {
	var x any = a
	switch v := x.(type) {
	case int:
		v += b
		if v > x.(int) {
			return v
		}
		return 1
	}
	return 0
}

type HNum interface {
	~int | ~int8 | ~uint8 | ~int64 | ~uint32
}

func hNeg[T HNum](a T) bool { return a-1 < a }

func HG4(a uint8, b int8, c uint32) (bool, bool, bool) { return hNeg(a), hNeg(b), hNeg(c) }

func hShr[T HNum](a T, n uint8) T { return a >> n << (n & 3) }

func HG11(a int8, b uint8, n uint8) (int8, uint8) { return hShr(a, n), hShr(b, n) }

func jInc(p *int) int { *p++; return *p }

type JC struct {
	n  int
	xs []int
	m  map[string]int
}

func (c *JC) inc() int { c.n++; return c.n }

func (c *JC) push(v int) int { c.xs = append(c.xs, v); return len(c.xs) }

func (c *JC) at(i int) int { return c.xs[i] }

func (c *JC) wr(i, v int) int { c.xs[i] = v; return v }

func (c *JC) get() int { return c.n }

func JB7(a int) int { c := JC{n: a}; c.push(1); return c.at(0)*3 + c.wr(0, a)*c.at(0) }

func JB14(a int) int {
	x := a
	if jInc(&x) > 3 || jInc(&x) > 3 {
		return x
	}
	return x * 100
}

func JB17(i, b int) int { c := JC{n: 1}; c.n = c.inc() / b; return c.n }

func JB22(i int) int {
	a := []int{1, 2, 3}
	r := 0
	for j, v := range a {
		a[2] = i
		r = r*5 + v + j
	}
	return r
}

func JB31(xs []int) (r int) {
a:
	for i := range xs {
	b:
		for j := range 5 {
			switch {
			case j == xs[i]:
				continue a
			case j > 3:
				break b
			case xs[i] == 9:
				break a
			}
			r += j
		}
		r += 100
	}
	return
}

type KC struct {
	n  int
	xs []int
	q  [3]int
	in KIn
}

type KIn struct {
	z  int
	ys []int
}

func (c *KC) inc() int { c.n++; return c.n }

func (c *KC) push(v int) int { c.xs = append(c.xs, v); return len(c.xs) }

func (c *KC) wr(i, v int) int { c.xs[i] = v; return v }

func (c *KC) wi(v int) int { c.in.z = v; return v }

func (c *KC) wq(v int) int { c.q[1] = v; return v }

func (n *KIn) bump() int { n.z++; return n.z }

func (n KIn) val() int { return n.z }

func kMk(a int) KC { return KC{n: a, xs: []int{1, 2, 3}, in: KIn{z: a, ys: []int{4, 5}}} }

func KA25(a int) int {
	c := kMk(a)
	c.q[c.inc()&1], c.q[2] = c.inc(), c.inc()
	return c.q[0]*100 + c.q[1]*10 + c.q[2]
}

func KA31(a, b int) (int, int) {
	xs := []int{1, 2, 3}
	a &= 1
	b &= 1
	xs[a], xs[b] = xs[b]+10, xs[a]+20
	return xs[0], xs[1]
}

func KA32(a, b int) (int, int) { xs := []int{1, 2, 3}; i := 0; i, xs[i], i = 1, a, 2; return xs[0], i }

type lOp func(int) int

type LP struct{ x, y int }

func (p LP) add(k int) int { return p.x + p.y*k }

func (p *LP) inc(k int) int { p.x += k; return p.x }

func lRun(x int, fs ...lOp) int {
	for _, f := range fs {
		x = f(x)
	}
	return x
}

func lRun2(x int, fs ...lOp) int {
	for i, f := range fs {
		if x > 100 {
			break
		}
		if f == nil {
			continue
		}
		x = f(x) + i
	}
	return x
}

func lRun3(x int, fs ...lOp) (int, bool) {
	for i, f := range fs {
		for j := 0; j < 3; j++ {
			if x == 7 {
				return i, true
			}
			if j == 1 {
				continue
			}
			x = f(x)
		}
	}
	return x, false
}

func lApn(n int, f lOp) func(int) int {
	return func(x int) int {
		for i := 0; i < n; i++ {
			x = f(x)
		}
		return x
	}
}

func LA2(a, b int) int {
	return lRun2(a, func(x int) int { return x + b }, nil, func(x int) int { return x * 20 }, func(x int) int { return x + b })
}

func LA3(a, b int) (int, bool) {
	return lRun3(a, func(x int) int { return x + 1 }, func(x int) int { return x * b })
}

func LA11(a, b int) int {
	fs := []lOp{func(x int) int { return x + a }}
	gs := append(fs, func(x int) int { return x * b })
	hs := append(fs, func(x int) int { return x - b })
	return lRun(1, gs...)*100 + lRun(1, hs...)
}

func LA12(a, b int) int {
	r := 0
	for i := 0; i < 3; i++ {
		r += lApn(i, func(x int) int { return x + a + i })(b)
	}
	return r
}

func LA39(a int) int { ps := []LP{{a, 1}, {2, 3}}; f := ps[0].add; ps[0].x = 9; return f(1) }

type mOp func(int) int

type MP struct{ x, y int }

func (p MP) add(k int) int { return p.x + p.y*k }

func (p *MP) inc(k int) int { p.x += k; return p.x }

func mDbl(x int) int { return x * 2 }

func mSuc(x int) int { return x + 1 }

func MA2(a int) int {
	var f mOp
	var p mOp
	for _, g := range []mOp{mSuc, mDbl} {
		n := g(a)
		h := func(x int) int { return x + n }
		p = f
		f = h
	}
	return p(1)*100 + f(1)
}

func MA3(a int) int {
	var f mOp
	var p mOp
	for _, g := range []mOp{mSuc, mDbl} {
		n := MP{g(a), 1}
		h := func(x int) int { n.x += x; return n.x }
		p = f
		f = h
	}
	return p(1)*100 + f(1)
}

func mWrap(f func(int) int) func(int) int { return func(x int) int { return f(x) + 1 } }

func MA14(a, b int) int { f := func(x int) int { return x + a }; g := mWrap(f); a = b; return g(2) }

func nEach(xs []int, f func(int)) {
	for _, x := range xs {
		f(x)
	}
}

func NA9(a, b int) int {
	x := a
	f := func(y int) int { x += y; g := func(z int) int { x *= 2; return x + z }; return g(y) }
	r := f(b)
	return r*10 + x
}

func NA18(xs []int, a int) int {
	r := 0
	nEach(xs, func(x int) {
		nEach(xs, func(y int) {
			if x > y {
				r++
			}
		})
	})
	return r
}

func NA24(a, b int) int {
	var s []int
	push := func(x int) { s = append(s, x) }
	pop := func() int { x := s[len(s)-1]; s = s[:len(s)-1]; return x }
	push(a)
	push(b)
	x := pop()
	push(x * 2)
	return pop()*10 + pop()
}

func NA28(a, b int) int {
	x := a
	f := func(y int) int { x += y; return x }
	if f(1) > 3 && f(1) > 5 || f(2) < 0 {
		return x
	}
	return x + 100
}

type OC struct {
	n  int
	b  bool
	xs []int
}

func (c *OC) inc() int { c.n++; return c.n }

func (c *OC) tog() bool { c.b = !c.b; return c.b }

func (c OC) val() int { return c.n }

func (c *OC) nx(v int) *OC { c.n += v; return c }

func (c *OC) pr(i int) (int, bool) {
	if i >= len(c.xs) {
		return 0, false
	}
	return c.xs[i], true
}

func OA6(a int) int { c := OC{n: a}; c.nx(c.inc()).nx(c.inc()); return c.n }

func OA21(a, b int) (r int) {
	switch x := a & 3; x {
	case 0, 2:
		if b > 3 {
			break
		}
		r = 1
		fallthrough
	case 1:
		r += 2
	case b:
		r = 9
	}
	return
}

type PInt interface {
	~int | ~int8 | ~int16 | ~int32 | ~int64 | ~uint8 | ~uint16 | ~uint32 | ~uint
}

func pAvg[T PInt](a, b T) T { return (a + b) / 2 }

func PA5(a, b int8, c, d uint8, e, f int) (int8, uint8, int) {
	return pAvg(a, b), pAvg(c, d), pAvg(e, f)
}

type PPair[A, B any] struct {
	a A
	b B
}

func (p PPair[A, B]) Swap() PPair[B, A] { return PPair[B, A]{p.b, p.a} }

func (p *PPair[A, B]) Set(a A) { p.a = a }

func pTy[T any](x T) string {
	switch v := any(x).(type) {
	case string:
		return v
	case int, int8:
		return "i"
	case []T:
		return "l"
	case PPair[int, string]:
		return v.b
	}
	return "?"
}

func PA15(a int, s string, b uint8) string {
	return pTy(s) + pTy(a) + pTy(b) + pTy(int8(b)) + pTy(PPair[int, string]{a, s}) + pTy(PPair[int, int]{a, a})
}

func pClamp[T cmp.Ordered](x, lo, hi T) T { return max(lo, min(x, hi)) }

func PA28(a, b, c int, s, t, u string, d, e, f int8) (int, string, int8) {
	return pClamp(a, b, c), pClamp(s, t, u), pClamp(d, e, f)
}

type qSt string

func (s qSt) Error() string { return string(s) }

var QS2 error = qSt("b")

var QN = errors.New("n")

func qTwo(a int) (int, error) {
	if a == 0 {
		return 5, QN
	}
	if a < 0 {
		return a, nil
	}
	return 0, QS2
}

func QB16(xs []int) (n int, bad bool) {
	for _, x := range xs {
		v, err := qTwo(x)
		if errors.Is(err, QN) {
			continue
		}
		if err != nil {
			return n, true
		}
		n += v
	}
	return n, false
}

func QB21(a int) bool { e1, e2 := QN, QS2; e1, e2 = e2, e1; return e2 == QN && e1 == QS2 }

type tOp func(int) int

func tDbl(x int) int { return x * 2 }

func tSuc(x int) int { return x + 1 }

func TA14(a int) int {
	x := a
	f := func(y int) int { return y + x }
	x++
	g := func(y int) int { return f(y) * x }
	x++
	return g(1) + f(1)
}

func TA17(a int) int {
	r := 0
	for _, f := range []tOp{tSuc, tDbl} {
		x := a
		g := func(y int) int { x = f(x + y); return x }
		r = r*10 + g(1) + g(2)
	}
	return r
}

func TA18(a int) int {
	r := 0
	for i, f := range []tOp{tSuc, tDbl, tSuc} {
		if i == 1 && a > 3 {
			continue
		}
		x := f(a)
		if x > 10 {
			r += 100
			break
		}
		r = r*10 + x
	}
	return r
}
