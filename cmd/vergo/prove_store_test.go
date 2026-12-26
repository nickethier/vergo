package main

import "testing"

// Methods that change elements of a slice that a struct holds.
const storeSource = `package pay

type Set struct{ words []uint64 }

func NewSet(n int) *Set          { return &Set{words: make([]uint64, n)} }
func (s *Set) Add(i uint64)      { s.words[i>>6] |= 1 << (i & 63) }
func (s *Set) Remove(i uint64)   { s.words[i>>6] &^= 1 << (i & 63) }
func (s *Set) Has(i uint64) bool { return s.words[i>>6]&(1<<(i&63)) != 0 }
func (s *Set) Clear() {
	for i := range s.words {
		s.words[i] = 0
	}
}
func (s *Set) Empty() bool {
	for _, w := range s.words {
		if w != 0 {
			return false
		}
	}
	return true
}

type Hist struct {
	counts []int
	total  int
}

func (h *Hist) Record(i int) bool {
	if i < 0 || i >= len(h.counts) {
		return false
	}
	h.counts[i]++
	h.total++
	return true
}
func (h *Hist) Reset() {
	for i := range h.counts {
		h.counts[i] = 0
	}
	h.total = 0
}

type Item struct {
	Name string
	Qty  int
}
type Cart struct {
	Items []Item
	Note  string
}

func (c *Cart) SetQty(i, q int) { c.Items[i].Qty = max(q, 0) }
func (c *Cart) Clamp(most int) {
	for i := range c.Items {
		if c.Items[i].Qty > most {
			c.Items[i].Qty = most
		}
	}
}

func Double(xs []int32) []int64 {
	out := make([]int64, len(xs))
	for i, x := range xs {
		out[i] = int64(x) * 2
	}
	return out
}

// From leaves the first elements alone.
func From(xs []int, first int) []int {
	out := append([]int(nil), xs...)
	for i := first; i < len(out); i++ {
		out[i] = 7
	}
	return out
}
`

const storeTests = `package pay

func inside(s Set, i uint64) bool { return i>>6 < uint64(len(s.words)) }

func RuleAddHas(s Set, i uint64) bool {
	if !inside(s, i) {
		return true
	}
	s.Add(i)
	return s.Has(i)
}
func RuleAddKeeps(s Set, i, j uint64) bool {
	if !inside(s, i) || !inside(s, j) {
		return true
	}
	had := s.Has(j)
	s.Add(i)
	return s.Has(j) == (had || i == j)
}
func RuleRemove(s Set, i, j uint64) bool {
	if !inside(s, i) || !inside(s, j) {
		return true
	}
	had := s.Has(j)
	s.Remove(i)
	return s.Has(j) == (had && i != j)
}
func RuleNewSet(i, j uint64) bool {
	if i >= 128 || j >= 128 {
		return true
	}
	s := NewSet(2)
	s.Add(i)
	return s.Has(j) == (i == j)
}
func RuleRecord(h Hist, i, j int) bool {
	if i < 0 || i >= len(h.counts) || j < 0 || j >= len(h.counts) {
		return true
	}
	old := h.counts[j]
	h.Record(i)
	return h.counts[j] == old || i == j && h.counts[j] == old+1
}
func RuleSetQty(c Cart, i, q int) bool {
	if i < 0 || i >= len(c.Items) {
		return true
	}
	name := c.Items[i].Name
	c.SetQty(i, q)
	return c.Items[i].Qty >= 0 && c.Items[i].Name == name
}

func RuleFalseAddKeeps(s Set, i, j uint64) bool {
	if !inside(s, i) || !inside(s, j) {
		return true
	}
	had := s.Has(j)
	s.Add(i)
	return s.Has(j) == had || i%64 != 3 || j%64 != 3
}
func RuleFalseRecord(h Hist, i int) bool {
	if i < 0 || i >= len(h.counts) {
		return true
	}
	old := h.counts[i]
	h.Record(i)
	return h.counts[i] > old
}
`

const storeLoopTests = `package pay

func RuleClear(s Set) bool { s.Clear(); return s.Empty() }
func RuleReset(h Hist, i int) bool {
	h.Reset()
	return h.total == 0 && (i < 0 || i >= len(h.counts) || h.counts[i] == 0)
}
func RuleClamp(c Cart, most, i int) bool {
	if i < 0 || i >= len(c.Items) {
		return true
	}
	old, note := c.Items[i], c.Note
	c.Clamp(most)
	return c.Items[i].Qty <= most && c.Items[i].Qty <= old.Qty && c.Items[i].Name == old.Name && c.Note == note
}
func RuleDouble(xs []int32, i int) bool {
	ys := Double(xs)
	return len(ys) == len(xs) && (i < 0 || i >= len(xs) || ys[i] == 2*int64(xs[i]))
}
func RuleFrom(xs []int, first, i int) bool {
	if first < 0 || i < 0 || i >= len(xs) {
		return true
	}
	ys := From(xs, first)
	return i < first && ys[i] == xs[i] || i >= first && ys[i] == 7
}

func RuleFalseClamp(c Cart, most, i int) bool {
	if i < 0 || i >= len(c.Items) {
		return true
	}
	c.Clamp(most)
	return c.Items[i].Qty == most
}
func RuleFalseFrom(xs []int, first, i int) bool {
	return first < 0 || i <= first || i >= len(xs) || From(xs, first)[i] == xs[i]
}
`

func TestStoredElementRules(t *testing.T) {
	proveRules(t, storeSource, storeTests, 8)
}

func TestStoringLoopRules(t *testing.T) {
	proveRules(t, storeSource, storeLoopTests, 7)
}
