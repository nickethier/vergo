package x

import (
	"bytes"
	"context"
	"errors"
	"fmt"
	"strings"
	"sync"
	"time"
)

type Pt struct{ A, B int }

func (p Pt) Sum() int  { return p.A + p.B }
func (p *Pt) Inc() int { p.A++; return p.A }

type Src interface {
	Num() int
	Next() Src
}
type It struct {
	V    int
	Meta any
	Run  func() int
	Ch   chan int
	Ctx  context.Context
	Err2 []error
}
type Holder struct {
	it  It
	its []It
	n   int
}

func mk(x int, m any) It { return It{V: x, Meta: m} }
func pn(x int) *Pt {
	if x > 2 {
		return nil
	}
	return &Pt{x, 1}
}
func eff(p *Pt) any { return p.Inc() }
func boom(x int) any {
	if x == 3 {
		panic("b")
	}
	return x
}

func A1(x int) int            { t := It{V: x, Meta: pn(x).A}; return t.V }
func A2(x int) int            { t := It{V: x, Run: pn(x).Sum}; return t.V }
func A3(x int) int            { t := It{V: x, Run: pn(x).Inc}; return t.V }
func A4(o Src) int            { t := It{V: 1, Run: o.Num}; return t.V }
func A5(o Src) int            { t := It{V: 1, Run: o.Next().Num}; return t.V }
func A6(x int) int            { t := It{V: x, Ch: make(chan int, x)}; return t.V }
func A7(x int) int            { t := It{V: x, Meta: make([]int, x&1023-5)}; return t.V }
func A8(xs []int) int         { t := It{V: 1, Meta: [3]int(xs)}; return t.V }
func A9(xs []int, i int) int  { t := It{V: 1, Meta: xs[i:]}; return t.V }
func A10(xs []int, i int) int { t := It{V: 1, Meta: &xs[i]}; return t.V }
func A11(x int) int           { t := It{V: x, Meta: 1 << x}; return t.V }
func A12(x int) int           { t := It{V: x, Meta: *pn(x)}; return t.V }
func A13(x int) int           { t := It{V: x, Meta: &pn(x).A}; return t.V }
func A14(x int) int {
	var v any = x
	if x > 1 {
		v = "a"
	}
	t := It{V: x, Meta: v.(int)}
	return t.V
}
func A15(x int) int { p := &Pt{x, 1}; t := It{V: p.A, Meta: p.Inc()}; return t.V*10 + p.A }
func A16(x int) int { p := &Pt{x, 1}; t := It{Meta: eff(p), V: p.A}; return t.V*10 + p.A }
func A17(x int) int { p := &Pt{x, 1}; t := mk(p.A, eff(p)); return t.V*10 + p.A }
func A18(x int) int { p := &Pt{x, 1}; var t It; t.Meta, t.V = eff(p), p.A; return t.V*10 + p.A }
func A19(x int) int { t := mk(x, boom(x)); return t.V }
func A20(x int) int { var t It; t.Meta = boom(x); return x }
func A21(x int) int {
	h := &Holder{}
	if x > 1 {
		h = nil
	}
	h.it.Meta = x
	return x
}
func A22(x int) int { h := &Holder{its: []It{{V: 1}}}; h.its[x&3].Meta = x; return x }
func A23(x int) int {
	var m map[string]It
	if x > 1 {
		m = map[string]It{}
	}
	m["a"] = It{Meta: x}
	return len(m)
}
func A24(x int) int { t := It{V: x, Meta: fmt.Sprintf("%d", x)}; return t.V }
func A25(x int) int {
	t := It{V: x, Meta: errors.New("a"), Err2: []error{nil, errors.New("b")}}
	return t.V
}
func A26(x int) int { t := It{V: x, Meta: func() int { return 1 / x }}; return t.V }
func A27(x int) int { t := It{V: x, Meta: strings.Repeat("a", x&31-3)}; return t.V }
func A28(x int) int { t := It{V: x, Ctx: context.WithValue(context.Background(), "k", x)}; return t.V }
func A29(x int) int { t := It{V: x, Ctx: context.WithValue(nil, "k", x)}; return t.V }
func A30(xs []int) int {
	t := It{V: 1, Meta: append(xs[:0], 9)}
	if len(xs) > 0 {
		return xs[0]
	}
	return t.V
}
func A31(xs []int) int {
	t := It{V: 1, Meta: copy(xs, []int{7})}
	if len(xs) > 0 {
		return xs[0]
	}
	return t.V
}
func A32(b []byte) int {
	r := bytes.NewReader(b)
	type w struct {
		n int
		r any
	}
	x := w{r.Len(), r}
	r.ReadByte()
	return x.n*10 + r.Len()
}
func A33(x int) int {
	m := map[int]int{1: 1}
	t := It{V: len(m), Meta: m}
	m[x] = 2
	return t.V*10 + len(m)
}
func A34(x int) int {
	m := map[int]int{1: 1}
	f := func() int { m[x] = 5; return 1 }
	t := It{V: len(m), Meta: f()}
	return t.V*10 + len(m)
}
func A35(x int) int {
	n := 0
	f := func() int { n += x; return n }
	t := It{Meta: f(), V: f()}
	return t.V*10 + n
}
func A36(x int) int {
	n := 0
	f := func() int { n += x; return n }
	t := It{Run: f, V: f()}
	return t.V*10 + n
}
func A37(x int) int {
	n := 0
	t := It{V: 1}
	t.Run = func() int { n += x; return n }
	if t.V > 0 {
		return n
	}
	return 1
}

type Sv struct {
	mu   sync.Mutex
	n    int
	hook func(int)
	now  func() time.Time
	xs   []It
}

func NewSv(h func(int)) *Sv { return &Sv{hook: h, now: time.Now} }
func (s *Sv) Add(x int, m any) int {
	s.mu.Lock()
	defer s.mu.Unlock()
	s.xs = append(s.xs, It{V: x, Meta: m})
	s.n += x
	return s.n
}
func (s *Sv) Top() (It, bool) {
	if len(s.xs) == 0 {
		return It{}, false
	}
	return s.xs[len(s.xs)-1], true
}
func A38(xs []int) int {
	s := NewSv(nil)
	for _, x := range xs {
		s.Add(x, xs)
	}
	t, ok := s.Top()
	if !ok {
		return -1
	}
	return s.n*10 + t.V
}
func A39(x int) (int, int) { s := NewSv(func(int) {}); return s.n, s.Add(x, nil) }
func A40(x int) int        { s := NewSv(nil); s.Add(x, 1); a := s.xs; s.Add(2, 1); return len(a)*10 + a[0].V }
func A41(x int) int {
	h := Holder{it: mk(x, x), its: []It{mk(1, nil)}}
	g := h
	g.its[0].V = 5
	g.it.V = 6
	return h.its[0].V*10 + h.it.V
}
func A42(xs []int, i int) int { t := mk(1, xs[i]); u := t; u.V++; t.Meta = u.Meta; return t.V*10 + u.V }
func A43(x int) int {
	ts := []It{mk(x, 1), mk(3, "a"), mk(1, nil)}
	for i, t := range ts {
		ts[0].V++
		ts[i].Meta = t
		x += t.V
	}
	return x*10 + ts[0].V
}
func A44(x int) int {
	ts := []It{mk(x, 1), mk(3, "a")}
	ts[0], ts[1] = ts[1], ts[0]
	p := &ts[1]
	p.Meta = 7
	p.V++
	return ts[0].V*10 + ts[1].V
}
func A45(x int) int {
	ts := map[string]*It{"a": {V: x, Meta: 1}}
	ts["a"].V++
	ts["a"].Meta = 2
	return ts["a"].V
}
