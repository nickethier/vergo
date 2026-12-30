package core

import (
	"strings"
	"testing"
)

// A copy follows a pointer through calls that return it. That is wrong if a call
// can return another pointer, if two lists share memory that both extend, or if
// Go leaves open whether a read comes before a call. The package chained of
// internal/hunt/testdata compares the accepted ones with compiled Go.
// Unfolding the whole rule can track aliases even when following a chain
// alone cannot. In particular Other and Element are ready but false.
func TestMadePointers(t *testing.T) {
	const code = `package shop

type Head struct{ id, code int }
type Part interface{ Size() int }
type Msg struct {
	Head
	list  []int
	parts []Part
}

func (m *Msg) Reply(r *Msg) *Msg {
	m.id = r.id
	if len(r.list) > 0 {
		m.list = []int{r.list[0]}
	}
	return m
}
func (m *Msg) Share(r *Msg) *Msg { m.list = r.list; return m }
func (m *Msg) Add(n int) *Msg    { m.list = append(m.list, n); return m }
func (m *Msg) Next() int         { m.id++; return m.id }
func (m *Msg) Limit(n int) *Msg {
	if n < 0 {
		return m
	}
	m.code = n
	return m
}
func (m *Msg) Maybe(n int) *Msg {
	if n < 0 {
		return nil
	}
	return m
}
func (m *Msg) Other(r *Msg, n int) *Msg {
	if n < 0 {
		return r
	}
	return m
}
func New(id int) *Msg { return &Msg{Head: Head{id: id}} }
func Checked(id int) *Msg {
	m := new(Msg)
	if id < 0 {
		return m.Limit(3)
	}
	m.id = id
	return m
}
func Two(id int) *Msg {
	m, r := new(Msg), New(id)
	if id < 0 {
		return m
	}
	return r
}

type Box struct{ m *Msg }
`
	rules := map[string]struct {
		body  string
		ready bool
	}{
		"Reply":     {"(id int) bool { r := &Msg{Head: Head{id: id}}; return new(Msg).Reply(r).id == id }", true},
		"Loop":      {"(id int, xs []int) bool { r := &Msg{}; r.id = id; for _, x := range xs { r.list = append(r.list, x) }; s := new(Msg).Reply(r); return s.id == id && len(s.list) <= 1 }", true},
		"Names":     {"(id int) bool { m := new(Msg); r := m.Reply(New(id)); r.id++; return m.id == id+1 }", true},
		"Itself":    {"(id int) bool { m := New(id).Add(1).Add(2); m.Reply(m); return m.id == id && len(m.list) == 1 }", true},
		"Again":     {"(id int) bool { m := New(id); if id > 3 { m = m.Add(1).Limit(id) }; return len(m.list) <= 1 }", true},
		"Pair":      {"(id int) bool { q, r := New(id), new(Msg); r.Reply(q).Add(1); return r.id == q.id }", true},
		"Checked":   {"(id int) bool { m := Checked(id).Add(id); return m.id == max(id, 0) }", true},
		"Declared":  {"(id int) bool { var m = New(id).Limit(2); return m.code == 2 }", true},
		"Two":       {"(id int) bool { m := Two(id).Limit(1).Reply(New(4)); return m.id == 4 }", true},
		"Nil":       {"(id int) bool { m := New(id); r := m.Maybe(id); return r == nil || r.Reply(m).id == id }", true},
		"Other":     {"(id int) bool { m, r := New(id), New(3); s := m.Other(r, id); s.id = 5; return m.id == 5 }", true},
		"Stored":    {"(id int) bool { m := New(id); b := Box{m: m.Limit(1)}; b.m.Reply(New(3)); return m.id == 3 }", true},
		"Shared":    {"(id int) bool { m := New(id).Add(1).Add(2).Add(3); r := new(Msg).Share(m); m.Add(4); r.Add(5); return m.list[3] == 4 }", false},
		"Element":   {"(id int) bool { m := New(id).Add(1); r := new(Msg).Share(m); r.list[0] = id; return m.list[0] == 1 }", true},
		"Order":     {"(id int) bool { m := New(id); return m.id+m.Reply(New(3)).id == id+3 }", false},
		"Literal":   {"(id int) bool { m := New(id); return new(Msg).Reply((&Msg{Head: Head{id: m.id}}).Add(m.Next())).id == id }", false},
		"Reassigns": {"(id int) bool { m := New(id); r := m.Limit(1); m = New(3); m.Reply(r).Add(1); return r.id == id }", true},
	}
	var b strings.Builder
	b.WriteString("package shop\n\n")
	for name, r := range rules {
		b.WriteString("func Rule" + name + r.body + "\n")
	}
	report, err := Rules(suggestModule(t, map[string]string{"code.go": code, "code_test.go": b.String()}), nil)
	if err != nil {
		t.Fatal(err, report.Errors)
	}
	if len(report.Rules) != len(rules) {
		t.Errorf("%d rules, want %d", len(report.Rules), len(rules))
	}
	for _, r := range report.Rules {
		if ready := r.Status == RuleReady; ready != rules[strings.TrimPrefix(r.Name, "Rule")].ready {
			t.Errorf("%s: ready %v, issue %+v", r.Name, ready, r.Issue)
		}
	}
}
