package x

import (
	"cmp"
	"errors"
	"iter"
	"maps"
	"slices"
	"sort"
	"strings"
)

type Pt struct{ A, B int }
type Emp struct {
	Name string
	Dept string
	Pay  int
	Tags []string
}
type Gr[K comparable, V any] struct {
	m     map[K][]V
	order []K
}

func NewGr[K comparable, V any]() *Gr[K, V] { return &Gr[K, V]{m: map[K][]V{}} }
func (g *Gr[K, V]) Add(k K, v V) int {
	if _, ok := g.m[k]; !ok {
		g.order = append(g.order, k)
	}
	g.m[k] = append(g.m[k], v)
	return len(g.m[k])
}
func (g *Gr[K, V]) All() iter.Seq2[K, []V] {
	return func(yield func(K, []V) bool) {
		for _, k := range g.order {
			if !yield(k, g.m[k]) {
				return
			}
		}
	}
}

type LRU struct {
	cap  int
	keys []string
	vals map[string]int
	hits int
}

func (l *LRU) Get(k string) (int, bool) {
	v, ok := l.vals[k]
	if ok {
		l.hits++
		i := slices.Index(l.keys, k)
		l.keys = append(slices.Delete(slices.Clone(l.keys), i, i+1), k)
	}
	return v, ok
}
func (l *LRU) Put(k string, v int) {
	if _, ok := l.vals[k]; !ok {
		if len(l.keys) >= l.cap {
			delete(l.vals, l.keys[0])
			l.keys = l.keys[1:]
		}
		l.keys = append(l.keys, k)
	}
	l.vals[k] = v
}

type Heap []int

func (h *Heap) Push(x int) {
	*h = append(*h, x)
	i := len(*h) - 1
	for i > 0 {
		p := (i - 1) / 2
		if (*h)[p] <= (*h)[i] {
			break
		}
		(*h)[p], (*h)[i] = (*h)[i], (*h)[p]
		i = p
	}
}

type M3 [3][3]int

func (m M3) T() (r M3) {
	for i := range 3 {
		for j := range 3 {
			r[j][i] = m[i][j]
		}
	}
	return
}

type State int

const (
	Idle State = iota
	Run
	Done
)

var next = map[State][]State{Idle: {Run}, Run: {Done, Idle}}

func (s *State) To(t State) error {
	if !slices.Contains(next[*s], t) {
		return errBad
	}
	*s = t
	return nil
}

var errBad = errors.New("bad")

func A1(ks []string) int {
	g := NewGr[string, int]()
	n := 0
	for i, k := range ks {
		n = n*3 + g.Add(k, i)
	}
	return n*10 + len(g.order)
}
func A2(ks []string) int {
	g := NewGr[string, int]()
	for i, k := range ks {
		g.Add(k, i)
	}
	n := 0
	for k, vs := range g.All() {
		n = n*5 + len(k) + len(vs)
	}
	return n
}
func A3(k string) (int, int) {
	l := &LRU{cap: 1, vals: map[string]int{}}
	l.Put("a", 1)
	l.Put(k, 2)
	v, _ := l.Get("a")
	return v, len(l.keys)
}
func A4(k string) int {
	l := &LRU{cap: 2, vals: map[string]int{}}
	l.Put("a", 1)
	l.Put(k, 2)
	l.Put("c", 3)
	return len(l.vals)*100 + l.vals["a"]*10 + l.hits
}
func A5(xs []int) []int {
	h := Heap{}
	for _, x := range xs {
		h.Push(x)
	}
	return h
}
func A6(xs []int) int {
	var h Heap
	for _, x := range xs {
		h.Push(x)
	}
	if len(h) == 0 {
		return 0
	}
	return h[0]
}
func A7(a, b int) int {
	m := M3{{a, 1, 2}, {3, b, 4}}
	t := m.T()
	return t[0][0]*100 + t[1][0]*10 + t[0][1]
}
func A8(a, b int) (int, bool) {
	s := Idle
	e := s.To(State(a))
	f := s.To(State(b))
	return int(s), errors.Is(e, errBad) != errors.Is(f, errBad)
}
func A9(es []Emp) int {
	slices.SortFunc(es, func(a, b Emp) int {
		return cmp.Or(cmp.Compare(a.Dept, b.Dept), cmp.Compare(a.Pay, b.Pay), cmp.Compare(a.Name, b.Name))
	})
	n := 0
	for _, e := range es {
		n = n*3 + e.Pay + len(e.Name)
	}
	return n
}
func A10(ns []string, ps []int) string {
	es := []Emp{}
	for i := range min(len(ns), len(ps)) {
		es = append(es, Emp{Name: ns[i], Pay: ps[i]})
	}
	sort.SliceStable(es, func(i, j int) bool { return es[i].Pay > es[j].Pay })
	out := []string{}
	for _, e := range es {
		out = append(out, e.Name)
	}
	return strings.Join(out, "|")
}
func A11(ns []string) map[string]int {
	m := map[string]int{}
	for _, n := range ns {
		m[strings.ToLower(n)] += len(n)
	}
	maps.DeleteFunc(m, func(k string, v int) bool { return v == 1 })
	return m
}
func A12(ns []string) string {
	m := map[string]int{}
	for _, n := range ns {
		m[n]++
	}
	ks := make([]string, 0, len(m))
	for k := range m {
		ks = append(ks, k)
	}
	sort.Strings(ks)
	return strings.Join(ks, ",")
}
func A13(ns []string) (string, int) {
	m := map[string]int{}
	best := ""
	for _, n := range ns {
		m[n]++
		if m[n] > m[best] || m[n] == m[best] && n < best {
			best = n
		}
	}
	return best, m[best]
}
func A14(a, b []int) []int {
	m := map[int]bool{}
	for _, x := range a {
		m[x] = true
	}
	var out []int
	for _, y := range b {
		if m[y] {
			out = append(out, y)
			delete(m, y)
		}
	}
	return out
}
func A15(xs []int) [][]int {
	var out [][]int
	for i, x := range xs {
		if i%2 == 0 {
			out = append(out, []int{x})
		} else {
			out[len(out)-1] = append(out[len(out)-1], x)
		}
	}
	return out
}
func A16(xs []int, k int) []int {
	if len(xs) == 0 {
		return nil
	}
	k = ((k % len(xs)) + len(xs)) % len(xs)
	return append(slices.Clone(xs[k:]), xs[:k]...)
}
func A17(xs []int, t int) (int, int) {
	m := map[int]int{}
	for i, x := range xs {
		if j, ok := m[t-x]; ok {
			return j, i
		}
		m[x] = i
	}
	return -1, -1
}
func A18(xs []int) int {
	best, cur := 0, 0
	for _, x := range xs {
		cur = max(cur+x, 0)
		best = max(best, cur)
	}
	return best
}
func A19(s string) bool {
	st := []byte{}
	for i := range len(s) {
		switch c := s[i]; c {
		case '(', ',':
			st = append(st, c)
		case ')', 'a':
			if len(st) == 0 {
				return false
			}
			st = st[:len(st)-1]
		}
	}
	return len(st) == 0
}
func A20(s, t string) int {
	d := make([]int, len(t)+1)
	for j := range d {
		d[j] = j
	}
	for i := 1; i <= len(s); i++ {
		p := d[0]
		d[0] = i
		for j := 1; j <= len(t); j++ {
			c := d[j]
			if s[i-1] == t[j-1] {
				d[j] = p
			} else {
				d[j] = 1 + min(p, c, d[j-1])
			}
			p = c
		}
	}
	return d[len(t)]
}
func A21(xs []int) int {
	lo, hi := 0, len(xs)
	for lo < hi {
		m := int(uint(lo+hi) >> 1)
		if xs[m] < 3 {
			lo = m + 1
		} else {
			hi = m
		}
	}
	return lo
}
func A22(xs []int) []int {
	ys := make([]int, len(xs))
	for i, x := range xs {
		ys[len(ys)-1-i] = x
	}
	return ys
}
func A23(xs []int) ([]int, []int) {
	var a, b []int
	for _, x := range xs {
		if x%2 == 0 {
			a = append(a, x)
		} else {
			b = append(b, x)
		}
	}
	return a, b
}
func A24(n int) []int {
	n &= 15
	s := make([]bool, n+1)
	var out []int
	for i := 2; i <= n; i++ {
		if s[i] {
			continue
		}
		out = append(out, i)
		for j := i * i; j <= n; j += i {
			s[j] = true
		}
	}
	return out
}
func A25(s string) string {
	var b strings.Builder
	n := 0
	for i := 0; i < len(s); i++ {
		n++
		if i+1 == len(s) || s[i+1] != s[i] {
			b.WriteByte(s[i])
			if n > 1 {
				b.WriteString(string(rune('0' + n)))
			}
			n = 0
		}
	}
	return b.String()
}
func A26(xs []int, w int) []int {
	w = w&3 + 1
	var out []int
	s := 0
	for i, x := range xs {
		s += x
		if i >= w {
			s -= xs[i-w]
		}
		if i >= w-1 {
			out = append(out, s)
		}
	}
	return out
}
func A27(e Emp) Emp {
	f := e
	f.Tags = append(f.Tags, "z")
	e.Pay++
	return Emp{e.Name + f.Dept, f.Name, e.Pay - f.Pay, f.Tags}
}
func A28(es []Emp) map[string]int {
	m := map[string]int{}
	for _, e := range es {
		if e.Pay > m[e.Dept] {
			m[e.Dept] = e.Pay
		}
	}
	return m
}
func A29(es []Emp) (Emp, bool) {
	i := slices.IndexFunc(es, func(e Emp) bool { return e.Pay > 2 })
	if i < 0 {
		return Emp{}, false
	}
	return es[i], true
}
func A30(xs []Pt) (r Pt) {
	for _, p := range xs {
		r = Pt{r.B + p.A, r.A - p.B}
	}
	return
}
