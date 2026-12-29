// Package chained passes pointers to new structs through methods that return
// them, also where two names, two lists or the order of a statement can show.
package chained

import "strconv"

type Hdr struct {
	Id   int
	Ok   bool
	Code int
}
type Q struct {
	Name string
	T    int
}
type RR interface{ Header() *Hdr }
type Msg struct {
	Hdr
	Zip bool
	Qs  []Q
	Ns  []int
	Ans []RR
}

func (h *Hdr) Mark(n int) *Hdr { h.Code += n; h.Ok = true; return h }
func (m *Msg) Reply(r *Msg) *Msg {
	m.Id = r.Id
	m.Ok = true
	if m.Code == 0 {
		m.Code = r.Code
	}
	if len(r.Qs) > 0 {
		m.Qs = []Q{r.Qs[0]}
	}
	return m
}
func (m *Msg) Rcode(r *Msg, c int) *Msg { m.Reply(r); m.Code = c; return m }
func (m *Msg) Share(r *Msg) *Msg        { m.Qs = r.Qs; m.Ns = r.Ns; return m }
func (m *Msg) Add(n int) *Msg           { m.Ns = append(m.Ns, n); return m }
func (m *Msg) Bump() *Msg               { m.Id++; return m }
func (m *Msg) Next() int                { m.Id++; return m.Id }
func (m *Msg) Early(n int) *Msg {
	if n < 0 {
		return m
	}
	m.Code = n
	if n > 10 {
		m.Code = 10
		return m
	}
	m.Id++
	return m
}
func (m *Msg) Self(n int) *Msg { m = m.Add(n); return m.Add(n + 1) }
func (m *Msg) Maybe(n int) *Msg {
	if n < 0 {
		return nil
	}
	m.Id = n
	return m
}
func (m *Msg) Other(r *Msg, b bool) *Msg {
	if b {
		return r
	}
	return m
}
func (m *Msg) Arg(r *Msg) *Msg { r.Id += m.Id; return r }
func (m *Msg) Fresh() *Msg     { return &Msg{Hdr: Hdr{Id: m.Id + 1}, Ns: m.Ns} }
func (m *Msg) Question(n string, t int) *Msg {
	m.Qs = make([]Q, 1)
	m.Qs[0] = Q{n, t}
	return m
}
func (m *Msg) Clear() *Msg { *m = Msg{Hdr: Hdr{Id: m.Id}}; return m }
func (m *Msg) Named(n int) (out *Msg) {
	out = m
	m.Id = n
	return
}
func (m *Msg) Deferred(n int) *Msg { defer func() { m.Id = n }(); return m }
func (m *Msg) First() string {
	if len(m.Qs) == 0 {
		return ""
	}
	return m.Qs[0].Name
}
func (m *Msg) Sum() int {
	n := m.Id*31 + m.Code*7 + len(m.Qs)
	if m.Ok {
		n++
	}
	for _, x := range m.Ns {
		n = n*3 + x
	}
	for _, q := range m.Qs {
		n = n*5 + q.T + len(q.Name)
	}
	return n
}
func (m *Msg) Down(n int) *Msg {
	if n <= 0 {
		return m
	}
	m.Ns = append(m.Ns, n)
	return m.Down(n - 1)
}
func (m Msg) Val(n int) Msg { m.Id = n; return m }

func NewMsg(id int) *Msg { return &Msg{Hdr: Hdr{Id: id}} }
func Made(id int) *Msg   { m := new(Msg); m.Id = id; m = m.Add(id); return m }
func Local(id int) *Msg  { var m Msg; m.Id = id; m.Add(id); return &m }
func Either(id int) *Msg {
	if id < 0 {
		return &Msg{Zip: true}
	}
	return &Msg{Hdr: Hdr{Id: id}}
}
func Room() *Msg            { return &Msg{Ns: make([]int, 0, 8)} }
func Same(m *Msg) *Msg      { m.Code++; return m }
func Pick(a, b *Msg) *Msg   { a.Id++; return b }
func ByValue(m Msg) *Msg    { m.Id++; return &m }
func sum2(a, b *Msg) int    { return a.Sum()*1000 + b.Sum() }
func add(a *Msg, n int) int { return a.Id*10 + n }
func req(id int, n []string) Msg {
	r := Msg{Hdr: Hdr{Id: id}}
	for _, x := range n {
		r.Qs = append(r.Qs, Q{x, 1})
	}
	return r
}

// Usual code.

func A1(id, c int, n []string) int {
	r := &Msg{Hdr: Hdr{Id: id, Code: c}}
	for _, x := range n {
		r.Qs = append(r.Qs, Q{x, 1})
	}
	s := new(Msg).Reply(r)
	return sum2(s, r)
}
func A2(id, c int) int { return new(Msg).Add(id).Add(c).Bump().Sum() }
func A3(id, c int) int { // two names
	m := new(Msg)
	r := m.Reply(&Msg{Hdr: Hdr{Id: id}})
	r.Id++
	m.Code = c
	return sum2(m, r)
}
func A4(id, c int) int { m := NewMsg(id).Add(c); m.Reply(m); return m.Sum() }
func A5(id, c int) int { m := &Msg{Hdr: Hdr{Id: id}}; m.Rcode(m, c).Bump(); return m.Sum() }
func A6(id, c int) int { m := NewMsg(id); m = m.Early(c); return m.Sum() }
func A7(id, c int) int { return new(Msg).Self(id).Self(c).Sum() }
func A8(id int, s string) int {
	q := new(Msg).Question(s, id)
	r := new(Msg).Rcode(q, 3)
	r.Qs[0].T++
	return sum2(q, r)
}
func A9(id, c int) int { m := Made(id).Clear().Add(c); return m.Sum() }
func A10(id, c int) int {
	m := Local(id)
	if c > 0 {
		m = m.Add(c)
	}
	for i := range c & 3 {
		m = m.Add(i).Bump()
	}
	return m.Sum()
}
func A11(id, c int) int { var m Msg; r := m.Add(id).Add(c); r.Id = c; return m.Sum() + r.Id }
func A12(id int) string { return new(Msg).Question(strconv.Itoa(id), 1).First() }
func A13(id, c int) int { m := ByValue(Msg{Hdr: Hdr{Id: id}}); return m.Add(c).Sum() }
func A14(id, c int) int { x := Msg{Hdr: Hdr{Id: id}}; m := ByValue(x).Add(c); return sum2(m, &x) }
func A15(id, c int) int { a, b := new(Msg), NewMsg(c); r := Pick(a, b); r.Id++; return sum2(a, b) }
func A16(id, c int) int { m := NewMsg(id); Same(m).Add(c); return m.Sum() }
func A17(id, c int) int { m := NewMsg(id); m.Mark(c).Mark(1); return m.Sum() }
func A18(id, c int) int { m := NewMsg(id); r := m.Fresh().Add(c); return sum2(m, r) }
func A19(id, c int) int {
	if r := new(Msg).Add(id); r.Id == 0 {
		return r.Add(c).Sum()
	}
	return 0
}
func A20(id, c int) int { m := NewMsg(id); return m.Arg(m.Add(c)).Sum() }
func A21(id, c int) int { return new(Msg).Reply(NewMsg(id).Early(c)).Sum() }
func A22(n []string, id int) int {
	total := 0
	for _, x := range n {
		m := NewMsg(id).Question(x, id)
		total += m.Bump().Sum()
	}
	return total
}
func A23(id, c int) int {
	n := 0
	for _, x := range NewMsg(id).Add(c).Add(id).Ns {
		n = n*3 + x
	}
	return n
}
func A24(id, c int) int {
	m := NewMsg(id)
	f := func(n int) { m.Add(n) }
	f(c)
	f(id)
	return m.Bump().Sum()
}
func A25(id, c int) int        { r := req(id, []string{"a"}); return new(Msg).Reply(&r).Add(c).Sum() }
func A26(id, c int) (int, int) { m := NewMsg(id); return m.Bump().Id, c }
func A27(id, c int) bool       { m := NewMsg(id).Early(c); return m.Id == id && len(m.Ns) == 0 && !m.Ok }

// Lists that two structs share.

func B1(id, c int) int {
	a := NewMsg(1).Add(id)
	b := new(Msg).Share(a)
	a.Add(1)
	b.Add(c)
	return sum2(a, b)
}
func B2(id, c int) int {
	a := Room().Add(id)
	b := new(Msg).Share(a)
	a.Add(1)
	b.Add(c)
	return sum2(a, b)
}
func B3(id, c int) int { a := Room(); b := new(Msg).Share(a); b.Add(c); a.Add(id); return sum2(a, b) }
func B4(id, c int) int {
	a := new(Msg).Question("x", id)
	b := new(Msg).Share(a)
	b.Qs[0].T = c
	return sum2(a, b)
}
func B5(id, c int) int {
	a := Room().Add(1)
	b := a.Fresh().Add(id)
	d := a.Fresh().Add(c)
	return sum2(b, d)
}
func B6(id, c int) int { a := Room().Add(1); b := new(Msg).Share(a).Add(id); return sum2(a, b) + c }
func B7(id, c int) int {
	a := new(Msg).Add(1).Add(2).Add(3)
	b := new(Msg).Share(a)
	a.Add(id)
	b.Add(c)
	return sum2(a, b)
}
func B8(id, c int) int { a := new(Msg).Add(id); b := new(Msg).Share(a); a.Ns[0] = c; return sum2(a, b) }
func B9(id, c int) int { m := Room().Add(id); r := m.Share(m).Add(c); return sum2(m, r) }
func B10(id, c int) int {
	m := Room().Add(id)
	old := m.Ns
	m.Add(c)
	m.Ns = old
	m.Add(1)
	return m.Sum()
}

// Other pointers.

func C1(id, c int) int {
	m := NewMsg(id)
	r := m.Maybe(c)
	if r == nil {
		return -1
	}
	r.Id++
	return m.Sum()
}
func C2(id, c int) int { m := NewMsg(id); r := m.Other(NewMsg(c), c > 0); r.Id++; return m.Sum() }
func C3(id, c int) int { m := Either(id).Add(c); return m.Sum() }
func C4(id, c int) int { m := NewMsg(id).Named(c); return m.Sum() }
func C5(id, c int) int { m := NewMsg(id).Deferred(c); return m.Sum() }
func C6(id, c int) int { m := NewMsg(id).Down(c & 3); return m.Sum() }
func C7(id, c int) int { m := NewMsg(id); r := m; m = NewMsg(c); r.Id++; return sum2(m, r) }
func C8(id, c int) int {
	m := NewMsg(id)
	if c > 0 {
		m = NewMsg(c)
	}
	return m.Bump().Sum()
}
func C9(id, c int) int {
	m := NewMsg(id)
	if m.Bump() == m {
		return c
	}
	return m.Sum()
}
func C10(id, c int) int { m := NewMsg(id).Val(c); return m.Sum() }

type Box struct {
	M *Msg
	N int
}

func C11(id, c int) int { b := Box{M: new(Msg).Add(id)}; b.M.Id = c; return b.M.Sum() }
func C12(id, c int) int { m := NewMsg(id); b := Box{M: m.Bump()}; b.M.Id += c; return m.Sum() }
func C13(id, c int) int { var b Box; b.M = NewMsg(id).Bump(); return b.M.Id + c }
func C14(id, c int) int { m := NewMsg(id); l := []*Msg{m.Bump(), m}; l[0].Id += c; return l[1].Sum() }
func C15(id, c int) int {
	var l []*Msg
	for i := range 3 {
		l = append(l, NewMsg(id+i).Add(c))
	}
	return l[0].Id*100 + l[2].Id
}
func C16(id, c int) int { m := NewMsg(id); p := &m; *p = NewMsg(c); return m.Bump().Sum() }
func C17(id, c int) int { m := NewMsg(id); f := func() { m = NewMsg(c) }; f(); return m.Bump().Sum() }
func C18(id, c int) int {
	var last *Msg
	for i := range 3 {
		m := NewMsg(id + i)
		if i == 1 {
			last = m.Add(c)
		}
	}
	return last.Sum()
}

// The order of one statement.

func D1(id, c int) int  { m := NewMsg(id); return m.Id + m.Bump().Id }
func D2(id, c int) int  { m := NewMsg(id); return m.Bump().Id + m.Id }
func D3(id, c int) int  { m := NewMsg(id); return m.Bump().Id*10 + m.Bump().Id }
func D4(id, c int) int  { m := NewMsg(id); return m.Bump().Add(m.Id).Sum() }
func D5(id, c int) int  { m := NewMsg(id); return m.Add(m.Next()).Add(m.Next()).Sum() }
func D6(id, c int) int  { m := NewMsg(id); a, b := m.Bump().Id, m.Id; return a*10 + b }
func D7(id, c int) int  { m := NewMsg(id); m.Id = m.Bump().Id + c; return m.Sum() }
func D8(id, c int) int  { m := NewMsg(id); m.Id += m.Bump().Id; return m.Sum() }
func D9(id, c int) int  { m := NewMsg(id); return add(m.Bump(), m.Next()) }
func D10(id, c int) int { m := NewMsg(id); return add(m, m.Bump().Id) }
func D11(id, c int) int { m := NewMsg(id); xs := []int{1, 2, 3}; return xs[c&3] + m.Bump().Id }
func D12(id, c int) int {
	m := NewMsg(id)
	if c > 0 && m.Bump().Id > 3 {
		return m.Sum()
	}
	return m.Id
}
func D13(id, c int) int {
	m := NewMsg(id)
	if m.Bump().Id > 3 && c > 0 || m.Bump().Id == 2 {
		return m.Sum()
	}
	return m.Id
}
func D14(id, c int) int { m := NewMsg(id); return sum2(m.Bump(), m.Add(c)) }
func D15(id, c int) int { m := NewMsg(id); return new(Msg).Reply(m.Bump()).Add(m.Next()).Sum() }
func D16(id, c int) int {
	m := NewMsg(id)
	x := c
	f := func() int { x++; return x }
	return m.Add(f()).Add(x).Sum()
}
func D17(id, c int) int { m := NewMsg(id); m.Add(c).Ns[0] = m.Next(); return m.Sum() }
func D18(id, c int) int { m := NewMsg(id); m.Ns = m.Add(c).Add(id).Ns[:1]; return m.Add(5).Sum() }
func D19(id, c int) int { m := NewMsg(id).Add(1); m.Ns[m.Bump().Id&0] = c; return m.Sum() }
func D20(id, c int) int {
	m := NewMsg(id)
	n := 0
	for m.Bump().Id < id+c&3 {
		n++
	}
	return n + m.Sum()
}
func D21(id, c int) int {
	m := NewMsg(id)
	switch m.Bump().Id {
	case c:
		return 1
	case m.Id:
		return 2
	}
	return 3
}
func D22(id, c int) int { m := &Msg{Hdr: Hdr{Id: c / id}}; return m.Add(id).Sum() }
func D23(id, c int) int { m := NewMsg(id); return (&Msg{Hdr: Hdr{Id: m.Id}}).Add(m.Next()).Sum() }
func D24(id, c int) int {
	m := NewMsg(id)
	r := &Msg{Hdr: Hdr{Id: m.Next()}, Ns: m.Add(c).Ns}
	return r.Sum()
}
func D25(id, c int) int { m := NewMsg(id); s := *m.Bump(); m.Bump(); return s.Id*10 + m.Id }
func D26(id, c int) int { m := NewMsg(id); return Pick(m.Bump(), m.Add(c)).Sum() }

// More ways to return a pointer.

func Checked(id, c int) *Msg {
	m := new(Msg)
	if c < 0 {
		return m.Bump()
	}
	m.Id = id
	if c == 0 {
		return m
	}
	for i := range 3 {
		if i == c {
			return m.Add(i)
		}
		m.Ns = append(m.Ns, i)
	}
	r := m
	return r.Add(c)
}
func Two(id, c int) *Msg {
	m, r := new(Msg), new(Msg)
	if c > 0 {
		return m
	}
	r.Id = id
	return r
}
func Shadow(id, c int) *Msg {
	m := NewMsg(id)
	if c > 0 {
		m := NewMsg(c)
		return m
	}
	return m
}
func Late(id, c int) *Msg {
	if c > 100 {
		return nil
	}
	m := NewMsg(id)
	return m
}
func Var(id, c int) *Msg {
	var m Msg
	p := &m
	if c > 0 {
		p.Id = c
		return &m
	}
	p.Id = id
	return p
}
func Loop(id, c int) *Msg {
	m := NewMsg(id)
	for i := range 3 {
		m := NewMsg(i)
		if i == c {
			return m
		}
	}
	return m
}
func Both(a, b *Msg, c int) *Msg {
	r := a.Reply(b)
	if c > 0 {
		return a.Add(c)
	}
	return r
}
func Back(m *Msg, c int) *Msg {
	x := m.Add(c)
	x = x.Bump()
	return x
}
func Again(m *Msg, c int) *Msg {
	m.Id = c
	m = NewMsg(c + 1)
	return m
}
func Chan(m *Msg, c int) (r *Msg) { r = m.Add(c); return r }

func E1(id, c int) int { m := Checked(id, c); r := m.Add(1); r.Id += 2; return m.Sum() }
func E2(id, c int) int { m := Checked(id, c&3).Add(9); return m.Sum() }
func E3(id, c int) int { return Two(id, c).Bump().Sum() }
func E4(id, c int) int { return Shadow(id, c).Bump().Sum() }
func E5(id, c int) int { return Late(id, c&63).Bump().Sum() }
func E6(id, c int) int { m := Var(id, c); m.Bump(); return m.Sum() }
func E7(id, c int) int { return Loop(id, c&3).Bump().Sum() }
func E8(id, c int) int {
	a, b := NewMsg(id), NewMsg(c).Question("ab", 2)
	r := Both(a, b, c)
	r.Bump()
	return sum2(a, b)
}
func E9(id, c int) int {
	a := NewMsg(id)
	b := NewMsg(c)
	r := Both(a, a, id)
	r.Bump()
	return sum2(a, b)
}
func E10(id, c int) int { a := NewMsg(id); r := Back(a, c); a.Id *= 2; return sum2(a, r) }
func E11(id, c int) int { a := NewMsg(id); r := Again(a, c); r.Bump(); return sum2(a, r) }
func E12(id, c int) int { a := NewMsg(id); r := Chan(a, c); r.Bump(); return sum2(a, r) }
func E13(id, c int) int {
	n := 0
	for i := range 3 {
		m := Checked(i, c&3)
		n = n*7 + m.Bump().Sum()
	}
	return n
}
func E14(id, c int) int { a := Checked(id, 1); b := Checked(c, 1); a.Add(5); return sum2(a, b) }
func E15(id, c int) int {
	m := Checked(id, c)
	if id > 0 {
		m = m.Reply(Checked(c, id))
	}
	return m.Sum()
}
func E16(m Msg, c int) int    { r := m.Add(c); m.Bump(); return sum2(r, &m) }
func E17(ns []int, c int) int { m := &Msg{Ns: ns}; m.Add(c); r := new(Msg).Share(m); return r.Sum() }
func E18(ns []int, c int) int {
	m := &Msg{Ns: ns}
	m.Add(c)
	return len(ns)*100 + new(Msg).Share(&Msg{Ns: ns}).Sum()
}
func E19(ns []int, c int) int {
	m := NewMsg(c)
	m.Ns = ns
	m.Add(1)
	m.Ns = ns
	m.Add(2)
	return m.Sum()
}
func E20(id, c int) (r int) {
	m := NewMsg(id)
	defer func() { r += m.Id }()
	return m.Add(c).Bump().Sum()
}
func E21(kv map[string]int, k string) int {
	m := new(Msg).Question(k, kv[k]).Add(len(kv))
	return m.Sum()
}
func E22(kv map[string]int, k string) int {
	m := NewMsg(kv[k])
	kv[k] = m.Bump().Id
	return m.Add(kv[k]).Sum()
}
func E23(id, c int) int { m := NewMsg(id); r := m.Mark(c); r.Code++; return m.Sum() }
func E24(id, c int) int { m := NewMsg(id); return m.Add(c).Add(len(m.Ns)).Sum() }
func E25(id, c int) int {
	m := NewMsg(id)
	xs := []int{1}
	f := func() *Msg { xs[0] = c; return m }
	return f().Add(xs[0]).Sum()
}
func E26(id, c int) int {
	m, n := NewMsg(id), c
	g := func() int { n++; return n }
	return m.Add(g()).Add(n).Sum()
}
func F1(id, c int) int { a, b := new(Msg), new(Msg); a.Bump(); b.Reply(a).Add(c); return sum2(a, b) }
func F2(id, c int) int {
	a, n, b := NewMsg(id), c, &Msg{Ns: []int{c}}
	b.Reply(a).Add(n)
	return sum2(a, b)
}
func F3(id, c int) int { m := NewMsg(id); a, n := m.Bump(), m.Next(); return a.Add(n).Sum() }
func F4(id, c int) int {
	m := NewMsg(id)
	a, n := &Msg{Hdr: Hdr{Id: m.Id}}, m.Next()
	return a.Add(n).Sum()
}
func F5(id, c int) int { m := NewMsg(id); n, a := m.Id, m.Bump(); return a.Add(n).Sum() }
func F6(id, c int) int {
	m := NewMsg(id)
	n, a := m.Next(), &Msg{Hdr: Hdr{Id: m.Id}}
	return a.Add(n).Sum()
}
func F7(id, c int) int  { a, n := &Msg{Hdr: Hdr{Id: 7 / id}}, 9/c; return a.Add(n).Sum() }
func F8(id, c int) int  { xs := []int{1, 2, 3}; n, a := xs[c&3], NewMsg(id); return a.Add(n).Sum() }
func F9(id, c int) int  { a, b := NewMsg(id), NewMsg(c); a, d := b, 3; a.Id = d; return sum2(a, b) }
func F10(id, c int) int { m := NewMsg(id); m, n := m.Bump(), c; return m.Add(n).Sum() }
func F11(id, c int) int { var a, b *Msg = NewMsg(id), NewMsg(c); return a.Reply(b).Sum() }
func F12(id, c int) int { var a = NewMsg(id).Add(c); var b *Msg = a.Bump(); b.Id++; return a.Sum() }

// Reads beside a call that Go does not order, with two structs and through an alias.

func G1(id, c int) int         { a := NewMsg(id); b := a.Bump(); return b.Id + a.Bump().Id }
func G2(id, c int) int         { a := NewMsg(id); b := NewMsg(c); return b.Id + a.Bump().Id }
func G3(id, c int) int         { a := NewMsg(id); b := a; return add(a.Bump(), b.Id) }
func G4(id, c int) int         { a := NewMsg(id); x := *a; return x.Id + a.Bump().Id }
func G5(id, c int) int         { var a Msg; return a.Id*3 + a.Bump().Id }
func G6(id, c int) int         { var a Msg; p := &a; return p.Id*3 + a.Bump().Id }
func G7(id, c int) int         { a := NewMsg(id).Add(c); return a.Ns[0] + len(a.Add(1).Ns) }
func G8(id, c int) int         { a := NewMsg(id).Add(c); return len(a.Ns)*10 + len(a.Add(1).Ns) }
func G9(id, c int) int         { a := NewMsg(id).Add(c); xs := a.Ns; return len(xs)*10 + len(a.Add(1).Ns) }
func G10(id, c int) int        { a := NewMsg(id); return new(Msg).Add(a.Id).Reply(a.Bump()).Sum() }
func G11(id, c int) int        { a := NewMsg(id); return a.Val(a.Bump().Id).Id + c }
func G12(id, c int) int        { a := NewMsg(id); b := a.Bump().Val(a.Next()); return b.Sum() }
func G13(id, c int) (int, int) { a := NewMsg(id); return a.Id, a.Bump().Id }
func G14(id, c int) (int, int) { a := NewMsg(id); return a.Bump().Id, a.Sum() }
func G15(id, c int) Hdr        { a := NewMsg(id); return Hdr{Id: a.Bump().Id, Code: a.Code + a.Id} }
func G16(id, c int) string {
	a := NewMsg(id).Question("q", c)
	return a.First() + a.Question("r", 1).First()
}
func G17(id, c int) string {
	a := NewMsg(id).Question("q", c)
	return a.Qs[0].Name + a.Question("r", 1).Qs[0].Name
}

// Pointers that a rule gets, and literals around pointers.

type Bld struct {
	N    int
	Xs   []int
	Name string
}

func (b *Bld) Put(x int) *Bld    { b.Xs = append(b.Xs, x); return b }
func (b *Bld) From(o *Bld) *Bld  { b.N += o.N; b.Xs = o.Xs; b.Name += o.Name; return b }
func (b *Bld) Inc() *Bld         { b.N++; return b }
func (b *Bld) Tick() int         { b.N++; return b.N }
func (b *Bld) Set(i, x int) *Bld { b.Xs[i] = x; return b }
func (b *Bld) Cut() *Bld         { b.Xs = b.Xs[:len(b.Xs)-1]; return b }
func (b *Bld) Each(f func(int)) *Bld {
	for _, x := range b.Xs {
		f(x)
	}
	return b
}
func (b *Bld) With(f func(*Bld)) *Bld { f(b); return b }
func (b *Bld) Text(s string) *Bld {
	switch {
	case s == "":
		return b
	case len(s) > 3:
		b.Name = s[:3]
	default:
		b.Name += s
	}
	return b
}
func (b *Bld) Sum() int {
	n := b.N*13 + len(b.Name)
	for _, x := range b.Xs {
		n = n*3 + x
	}
	return n
}
func NewBld(n int) *Bld   { return &Bld{N: n} }
func CopyOf(b *Bld) *Bld  { c := *b; return &c }
func Counted(b *Bld) *Bld { return NewBld(b.Tick()) }

func H1(b *Bld, x int) int {
	if b == nil {
		return 0
	}
	r := b.Put(x)
	r.N++
	return b.Sum()
}
func H2(b *Bld, x int) int { return b.From(Counted(NewBld(x))).Put(x).Sum() }
func H3(b *Bld, x int) int { b.From(Counted(b)); return b.Sum() }
func H4(b, c *Bld, x int) int {
	if b == nil || c == nil {
		return 0
	}
	b.From(c).Inc()
	return b.Sum()*7 + c.Sum()
}
func H5(b *Bld, x int) int {
	if b == nil {
		return 0
	}
	b = b.Put(x).Inc()
	return b.Sum()
}
func H6(x, y int) int {
	b := NewBld(x)
	n := 0
	b.Put(x).Put(y).Each(func(i int) { n += i }).Inc()
	return n*5 + b.Sum()
}
func H7(x, y int) int { b := NewBld(x).With(func(b *Bld) { b.Put(y).Inc() }); return b.Sum() }
func H8(x, y int) int {
	b := NewBld(x)
	f := func() int { return b.N }
	r := b.Inc()
	r.N += y
	return f()
}
func H9(x, y int) int {
	b := Bld{N: x}
	p := &b
	f := func() int { return b.N }
	p.Inc().N += y
	return f()
}
func H10(x, y int) int {
	b := NewBld(x)
	f := func() *Bld { return b.Inc() }
	return f().Put(y).Sum() + f().N
}
func H11(x, y int) int { b := NewBld(x).Put(1).Put(2); return b.Set(x&1, y).Sum() }
func H12(x, y int) int {
	b := NewBld(x).Put(1).Put(2)
	c := CopyOf(b)
	c.Set(0, y)
	return b.Sum()*3 + c.Sum()
}
func H13(x, y int) int {
	b := NewBld(x).Put(1).Put(2)
	c := CopyOf(b)
	c.Put(y)
	b.Put(x)
	return b.Sum()*3 + c.Sum()
}
func H14(x, y int) int {
	b := NewBld(x).Put(1).Put(2).Put(3).Cut()
	c := CopyOf(b).Put(y)
	return b.Sum()*3 + c.Sum()
}
func H15(x, y int) int {
	b := NewBld(x).Put(1).Put(2).Put(3)
	xs := b.Xs
	b.Cut().Put(y)
	return b.Sum()*3 + xs[2]
}
func H16(x int, s string) int { return NewBld(x).Text(s).Text("ab").Text(s).Sum() }
func H17(x, y int) int {
	b := NewBld(x)
	for i := 0; i < y&3; i++ {
		b = b.Put(i).From(NewBld(i)).Inc()
	}
	return b.Sum()
}
func H18(x, y int) int {
	b := NewBld(x)
	for i := range y & 3 {
		c := NewBld(i)
		if i == 1 {
			continue
		}
		b.From(c.Put(i).Text("z"))
		if b.N > 5 {
			break
		}
	}
	return b.Sum()
}
func H19(x, y int) int        { b := NewBld(x); defer b.Inc(); return b.Put(y).Sum() }
func H20(xs []int, y int) int { b := NewBld(y); b.Xs = xs; return b.Put(y).Sum()*2 + len(xs) }
func H21(xs []int, y int) int {
	b := NewBld(y)
	b.Xs = append([]int(nil), xs...)
	b.Put(y)
	for i := range b.Xs {
		b.Xs[i] += i
	}
	return b.Inc().Sum()
}
func H22(x, y int) int { b := new(Bld).Text("a"); c := *b.Inc(); b.Inc(); return c.N*10 + b.N + x }
func H23(x, y int) int {
	m := map[int]int{}
	NewBld(x).Put(y).Put(x).Each(func(i int) { m[i]++ })
	return m[x]*10 + m[y]
}
func H24(x, y int) int      { b := NewBld(x); b.Put(NewBld(y).Put(b.Tick()).Sum()).Put(b.N); return b.Sum() }
func H25(x, y int) int      { b := NewBld(x); s := []int{b.Inc().N, b.Inc().N}; return s[0]*10 + s[1] }
func H26(b *Bld, x int) int { c := NewBld(x).From(b); c.Put(1); b.Put(2); return b.Sum()*3 + c.Sum() }
func H27(b *Bld, x int) int { c := b.Put(x); d := NewBld(x).From(c); return d.Inc().Sum()*3 + b.Sum() }
func H28(x, y int) int {
	b := NewBld(x)
	goto next
next:
	b = b.Put(y)
	if len(b.Xs) < 3 {
		goto next
	}
	return b.Sum()
}
func H29(x, y int) int {
	b := NewBld(x)
	{
		b := NewBld(y)
		b.Put(1)
	}
	return b.Put(y).Sum()
}
func H30(x, y int) int {
	b, c := NewBld(x), NewBld(y)
	p, q := b, c
	p.Put(1).From(q)
	q.Inc()
	return b.Sum()*5 + c.Sum()
}

// Fields of another struct as arguments of a chain.

type Opt struct {
	A, B int
	Sub  struct{ C int }
	Next *Opt
	Do   func(int) int
}
type Pair struct {
	O *Opt
	N int
}

func (o *Opt) Up() int             { o.A++; o.B++; o.Sub.C++; return o.A }
func (b *Bld) Use(o *Opt) *Bld     { b.N += o.Up(); return b }
func (b *Bld) UsePair(p Pair) *Bld { b.N += p.O.Up(); return b }
func (b *Bld) UseInt(p *int) *Bld  { *p += 3; return b }
func (b *Bld) UseAny(p any) *Bld {
	if o, ok := p.(*Opt); ok {
		o.Up()
	}
	return b.Inc()
}
func NewOpt(a, b int) *Opt { return &Opt{A: a, B: b} }

func J1(x, y int) int { o := NewOpt(x, y); return NewBld(1).Put(o.A).Put(o.B).Put(o.Sub.C).Sum() }
func J2(x, y int) int { o := NewOpt(x, y); return NewBld(1).Use(o).Put(o.B).Sum() }
func J3(x, y int) int { o := NewOpt(x, y); return NewBld(1).Put(o.Up()).Put(o.B).Sum() }
func J4(x, y int) int { o := NewOpt(x, y); return NewBld(1).UsePair(Pair{O: o}).Put(o.B).Sum() }
func J5(x, y int) int { o := NewOpt(x, y); return NewBld(1).UseInt(&o.B).Put(o.B).Sum() }
func J6(x, y int) int { o := NewOpt(x, y); return NewBld(1).UseAny(o).Put(o.B).Sum() }
func J7(x, y int) int {
	o := NewOpt(x, y)
	return NewBld(1).Put(1).With(func(b *Bld) { o.Up() }).Put(o.B).Sum()
}
func J8(x, y int) int {
	o := NewOpt(x, y)
	f := func() int { return o.Up() }
	return NewBld(1).Put(f()).Put(o.B).Sum()
}
func J9(x, y int) int       { b := NewBld(x); c := NewBld(y); return b.Put(c.N).Put(c.N + 1).Sum() }
func J10(x, y int) int      { b := NewBld(x); return b.Inc().Put(b.N).Sum() }
func J11(x, y int) int      { b := NewBld(x); c := b; return b.Inc().Put(c.N).Sum() }
func J12(o *Opt, x int) int { return NewBld(x).Put(o.A).Put(o.B).Sum() }
func J13(x, y int) int {
	o := NewOpt(x, y)
	p := Pair{O: o}
	return NewBld(1).UsePair(p).Put(o.Sub.C).Sum()
}
func J14(x, y int) int {
	o := NewOpt(x, y)
	s := []*Opt{o}
	return NewBld(1).Put(s[0].Up()).Put(o.B).Sum()
}

var kept *Opt

func (b *Bld) Global() *Bld {
	if kept != nil {
		kept.Up()
	}
	return b
}
func J15(x, y int) int { o := NewOpt(x, y); kept = o; return NewBld(1).Global().Put(o.B).Sum() }

type Cfg struct {
	Name string
	Max  int
	Tags []string
}

func J16(c *Cfg, x int) int { return NewBld(x).Text(c.Name).Put(c.Max).Sum() }
func J17(c *Cfg, x int) int {
	if c == nil {
		return -1
	}
	b := NewBld(x).Text(c.Name).Put(c.Max)
	for _, t := range c.Tags {
		b = b.Put(len(t)).Text(t)
	}
	return b.Sum()
}

type Num struct{ N, M int }
type Link struct{ P *Num }

func (n *Num) Up() *Num { n.N++; n.M += 2; return n }
func (b *Bld) Hidden(v any) *Bld {
	switch v := v.(type) {
	case Link:
		v.P.Up()
	case *Num:
		v.Up()
	}
	return b
}
func (b *Bld) Linked(l Link) *Bld { l.P.Up(); return b }
func (b *Bld) Many(l ...*Num) *Bld {
	for _, n := range l {
		n.Up()
	}
	return b
}
func (b *Bld) Direct(n *Num) *Bld     { n.Up(); return b }
func (b *Bld) Got(n *Num, v int) *Bld { b.N += n.N * v; return b }

func K1(x, y int) int  { n := &Num{x, y}; return NewBld(1).Hidden(Link{n}).Put(n.M).Sum() }
func K2(x, y int) int  { n := &Num{x, y}; return NewBld(1).Hidden(n).Put(n.M).Sum() }
func K3(x, y int) int  { n := &Num{x, y}; return NewBld(1).Linked(Link{n}).Put(n.M).Sum() }
func K4(x, y int) int  { n := &Num{x, y}; return NewBld(1).Many(n).Put(n.M).Sum() }
func K5(x, y int) int  { n := &Num{x, y}; return NewBld(1).Direct(n).Put(n.M).Sum() }
func K6(x, y int) int  { n := &Num{x, y}; return NewBld(1).Put(n.N).Got(n, n.M).Sum() }
func K7(x, y int) int  { n := &Num{x, y}; return NewBld(1).Put(n.N).Got(n.Up(), n.M).Sum() }
func K8(x, y int) int  { n := &Num{x, y}; return NewBld(1).Got(n.Up(), 2).Put(3).Sum() + x }
func K9(x, y int) int  { n := &Num{x, y}; return NewBld(1).Put(3).Got(n.Up(), y).Sum() }
func K10(x, y int) int { n := &Num{x, y}; return NewBld(n.N).Put(n.M).Got(n.Up(), y).Sum() }
func K11(x, y int) int { n := &Num{x, y}; return NewBld(1).Got((&Num{n.N, 2}).Up(), n.M).Sum() }
func K12(x, y int) int { n := &Num{x, y}; return NewBld(1).Got((&Num{n.N, 2}).Up(), n.Up().M).Sum() }
func K13(x, y int) int {
	n, k := &Num{x, y}, &Num{y, x}
	return NewBld(1).Got(n.Up(), k.M).Got(k.Up(), 2).Sum()
}
func K14(x, y int) int { var n Num; n.N = x; return NewBld(1).Direct(&n).Put(n.M).Sum() }
func K15(x, y int) int { n := Num{x, y}; return NewBld(1).Put(n.N).Put(n.M).Got(&n, 2).Sum() }
func K16(x, y int) int { n := Num{x, y}; m := n; return NewBld(1).Direct(&n).Put(m.M).Sum() }
func K17(x, y int) int { n := &Num{x, y}; k := n; return NewBld(1).Direct(k).Put(n.M).Sum() }
