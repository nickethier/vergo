package x

import (
	"errors"
	"fmt"
	"slices"
	"strings"
)

type Pt struct{ A, B int }
type Src interface {
	Num() int
	List() []int
	Pts() []Pt
	Ptr() *Pt
	Name(k string) string
	Get(k string) (Pt, error)
	Next() Src
	All() []Src
	Raw() []byte
}
type Fix struct {
	n   int
	xs  []int
	raw []byte
}

func (f Fix) Num() int             { return f.n }
func (f Fix) List() []int          { return f.xs }
func (f Fix) Pts() []Pt            { return []Pt{{f.n, 1}} }
func (f Fix) Ptr() *Pt             { return &Pt{f.n, 2} }
func (f Fix) Name(k string) string { return k + "x" }
func (f Fix) Get(k string) (Pt, error) {
	if k == "" {
		return Pt{}, errEmpty
	}
	return Pt{len(k), f.n}, nil
}
func (f Fix) Next() Src   { return nil }
func (f Fix) All() []Src  { return []Src{f, nil} }
func (f Fix) Raw() []byte { return f.raw }

var errEmpty = errors.New("empty")

type Svc struct {
	src  Src
	seen map[string]Pt
	log  any
	on   func(string)
	n    int
	last []int
	cur  Pt
}

func NewSvc(s Src, on func(string)) *Svc { return &Svc{src: s, seen: map[string]Pt{}, log: s, on: on} }
func (s *Svc) get(k string) (Pt, error) {
	if p, ok := s.seen[k]; ok {
		return p, nil
	}
	p, err := s.src.Get(k)
	if err != nil {
		return Pt{}, fmt.Errorf("get %s: %w", k, err)
	}
	s.seen[k] = p
	s.n++
	return p, nil
}
func (s *Svc) pull() int { s.last = s.src.List(); s.n += len(s.last); return s.n }
func (s *Svc) step() bool {
	if s.src == nil {
		return false
	}
	s.src = s.src.Next()
	s.n++
	return s.src != nil
}

func A1(o Src, k string) int {
	s := NewSvc(o, nil)
	p, err := s.get(k)
	if err != nil {
		return -1
	}
	q, _ := s.get(k)
	return p.A*10 + q.B + s.n
}
func A2(o Src, k string) (int, int) { s := NewSvc(o, nil); return s.n, s.pull() }
func A3(o Src) int {
	s := NewSvc(o, nil)
	a := s.pull()
	xs := s.last
	b := s.pull()
	return a*100 + b*10 + len(xs)
}
func A4(o Src) int {
	s := NewSvc(o, nil)
	for range 3 {
		if !s.step() {
			break
		}
	}
	return s.n
}
func A5(o Src) int {
	p := o.Ptr()
	if p == nil {
		return 0
	}
	a := p.A
	o.Num()
	return a*3 + p.A
}
func A6(o Src) int {
	xs := o.List()
	ys := slices.Clone(xs)
	slices.Sort(ys)
	n := 0
	for i := range ys {
		n = n*3 + ys[i] - xs[i]
	}
	return n
}
func A7(o Src) int {
	xs := o.Pts()
	n := 0
	for i := range xs {
		p := &xs[i]
		n = n*3 + p.A
	}
	return n
}
func A8(o Src) int {
	n := 0
	for _, q := range o.All() {
		if q == nil {
			n += 100
			continue
		}
		n = n*3 + q.Num()
		for _, x := range q.List() {
			n += x
		}
	}
	return n
}
func A9(o Src) int  { a, b := o.Num(), o.Num(); return a*3 + b }
func A10(o Src) int { return o.Num()*9 + o.Num()*3 + o.Num() }
func A11(o Src, x int) int {
	fs := []Src{Fix{n: x}, o, nil}
	n := 0
	for _, f := range fs {
		if f != nil {
			n = n*5 + f.Num()
		}
	}
	return n
}
func A12(o Src, x int) int {
	var s Src = Fix{n: x, xs: []int{1, 2}}
	if x > 2 {
		s = o
	}
	if s == nil {
		return -1
	}
	return len(s.List())*10 + s.Num()
}
func A13(b []byte) int {
	for _, q := range (Fix{raw: b}).All() {
		if q == nil {
			return -1
		}
		if r := q.Raw(); len(r) > 1 {
			return len(r)
		}
	}
	return 0
}
func A14(o Src) string { return o.Name("a") + fmt.Sprintf("%03d", o.Num()) + o.Name(o.Name("b")) }
func A15(o Src) bool {
	s := NewSvc(o, func(string) {})
	_, err := s.get("q")
	return errors.Is(err, errEmpty)
}
func A16(x int) bool {
	s := NewSvc(Fix{n: x}, nil)
	_, err := s.get("")
	return errors.Is(err, errEmpty)
}
func A17(x int, k string) int {
	s := NewSvc(Fix{n: x}, nil)
	p, _ := s.get(k)
	q, _ := s.get("zz")
	return p.A*100 + q.A*10 + s.n
}
func A18(o Src) int {
	xs := append([]int{7}, o.List()...)
	xs[0] = 2
	n := 0
	for _, x := range xs {
		n = n*3 + x
	}
	return n
}
func A19(o Src) int { p := *o.Ptr(); p.A++; return p.A }
func A20(o Src) int {
	q := o
	for i := range 3 {
		if q == nil {
			return i
		}
		q = q.Next()
	}
	return 9
}
func A21(o Src) (n int) { defer func() { n += o.Num() }(); n = o.Num() * 2; return n }
func A22(o Src) int     { f := o.Num; return f()*3 + f() }
func A23(o Src) int {
	sum := 0
	add := func(x int) { sum = sum*3 + x + o.Num() }
	for _, x := range o.List() {
		add(x)
	}
	return sum
}
func A24(o Src) int { return slices.Max(append(o.List(), 0)) }
func A25(o Src) int { return slices.Index(o.List(), o.Num()) }
func A26(o Src) int { return strings.Count(o.Name("a"), "a") + strings.Count(string(o.Raw()), "a") }
func A27(o Src) int { r := o.Raw(); s := string(r); t := string(o.Raw()); return len(s)*10 + len(t) }
func A28(o Src, ks []string) int {
	s := NewSvc(o, nil)
	n := 0
	for _, k := range ks {
		p, err := s.get(k)
		if err != nil {
			continue
		}
		n = n*3 + p.A
	}
	return n*10 + s.n
}
func A29(o Src, ks []string) map[string]int {
	m := map[string]int{}
	for _, k := range ks {
		m[k] += o.Num()
	}
	return m
}
func A30(o Src) int {
	m := map[string]int{"a": o.Num()}
	m["b"], m["a"] = m["a"], o.Num()
	return m["a"]*10 + m["b"]
}
func A31(o Src) (int, []int) { s := &Svc{src: o}; xs := s.last; s.pull(); return len(xs), s.last }
func A32(o Src) int {
	if o.Num() > 1 && o.Num() < 1 {
		return 1
	}
	return 2
}
func A33(o Src) int {
	switch o.Num() {
	case o.Num():
		return 1
	case 2:
		return 2
	}
	return 3
}
func A34(o Src) int {
	p, q := o.Ptr(), o.Ptr()
	if p == nil || q == nil {
		return -1
	}
	if p == q {
		return 1
	}
	return 0
}
func A35(o Src) int { s := Svc{src: o}; t := s; t.pull(); return s.n*10 + t.n - len(t.last) }
func A36(o Src) int {
	p, err := o.Get("a")
	if err != nil {
		return p.A
	}
	return p.B
}
func A37(o Src) int {
	xs := o.All()
	if len(xs) > 1 && xs[0] != nil && xs[1] != nil {
		return xs[0].Num()*3 + xs[1].Num()
	}
	return -1
}
func A38(o Src) int {
	xs := o.All()
	if len(xs) > 0 && xs[0] != nil {
		a := xs[0].Num()
		b := xs[0].Num()
		return a*3 + b
	}
	return -1
}

// HeldOnly keeps the service and never calls it, so its model has no unknown
// calls and Lean could run it.
type held struct {
	from Src
	n    int
}

func HeldOnly(s Src, n int) int {
	h := held{from: s, n: n}
	h.n++
	return h.n
}
