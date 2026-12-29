// Package filters has filters that write over the list that they read, and
// loops that move, sort and copy the elements of a list.
package filters

import (
	"slices"
	"sort"
	"strings"
)

func F1(xs []int) []int {
	out := xs[:0]
	for _, x := range xs {
		if x > 0 {
			out = append(out, x)
		}
	}
	return out
}
func F2(xs []int) []int {
	out := xs[:0]
	for i := 0; i < len(xs); i++ {
		if xs[i]&1 == 0 {
			out = append(out, xs[i]*2)
		}
	}
	return out
}
func F3(xs []int) []int { // reads after the append
	out := xs[:0]
	for i := 0; i < len(xs); i++ {
		out = append(out, xs[i]*2)
		if xs[i] > 4 {
			break
		}
	}
	return out
}
func F4(xs []int) []int { // two per pass
	out := xs[:0]
	for _, x := range xs {
		out = append(out, x, x+1)
	}
	return out
}
func F5(xs []int) []int { // two per pass, one at a time
	out := xs[:0]
	for _, x := range xs {
		out = append(out, x)
		out = append(out, x+1)
	}
	return out
}
func F6(xs []int) []int { // looks back
	out := xs[:0]
	for i := range xs {
		if i == 0 || xs[i] != xs[i-1] {
			out = append(out, xs[i])
		}
	}
	return out
}
func F7(xs []int) []int { // compares with the result
	out := xs[:0]
	for _, x := range xs {
		if len(out) == 0 || out[len(out)-1] != x {
			out = append(out, x)
		}
	}
	return out
}
func F8(xs []int) int { // uses the input later
	out := xs[:0]
	for _, x := range xs {
		if x > 0 {
			out = append(out, x)
		}
	}
	n := 0
	for _, x := range xs {
		n = n*3 + x
	}
	return n + len(out)
}
func F9(xs []int) []int { // from the first match
	out := xs[:1]
	for _, x := range xs {
		out = append(out, x)
	}
	return out
}
func F10(xs, ys []int) []int { // nested loop
	out := xs[:0]
	for _, x := range xs {
		found := false
		for _, y := range ys {
			if x == y {
				found = true
			}
		}
		if !found {
			out = append(out, x)
		}
	}
	return out
}
func F11(xs, ys []int) []int { // appends in the inner loop
	out := xs[:0]
	for _, x := range xs {
		for _, y := range ys {
			if x == y {
				out = append(out, x)
			}
		}
	}
	return out
}
func F12(xs []int) []int { // backwards
	out := xs[:0]
	for i := len(xs) - 1; i >= 0; i-- {
		out = append(out, xs[i])
	}
	return out
}
func F13(xs []int) []int { // skips the index
	out := xs[:0]
	for i := 0; i < len(xs); i += 2 {
		out = append(out, xs[i])
	}
	return out
}
func F14(xs []int) []int { // starts later
	out := xs[:0]
	for i := 1; i < len(xs); i++ {
		if xs[i] > 0 {
			out = append(out, xs[i])
		}
	}
	return out
}
func F15(xs []int) []int { // starts before
	out := xs[:0]
	out = append(out, 7)
	for i := 0; i < len(xs); i++ {
		out = append(out, xs[i])
	}
	return out
}
func F16(xs []int, n int) []int { // starts again
	out := xs[:0]
	for i := 0; i < len(xs); i++ {
		out = append(out, xs[i]+1)
		if n > 0 && i == 2 {
			i, n = -1, n-1
			n &= 3
			out = out[:0]
		}
	}
	return out
}

type Rec struct {
	K  string
	On bool
}
type Set struct {
	Recs []Rec
	N    int
}

func F17(rs []Rec) []Rec {
	out := rs[:0]
	for _, r := range rs {
		if r.On {
			out = append(out, r)
		}
	}
	return out
}
func (s *Set) Prune() {
	kept := s.Recs[:0]
	for _, r := range s.Recs {
		if r.On {
			kept = append(kept, r)
		}
	}
	s.Recs = kept
	s.N = len(kept)
}
func F18(a, b string, x, y bool) int {
	s := Set{Recs: []Rec{{a, x}, {b, y}}}
	s.Prune()
	n := s.N
	for _, r := range s.Recs {
		n += len(r.K)
	}
	return n
}
func F19(a, b int) int {
	xs := []int{a, 3, b}
	out := xs[:0]
	for _, x := range xs {
		if x > 0 {
			out = append(out, x)
		}
	}
	return len(out)
}
func F20(a, b int) int {
	xs := []int{a, 3, b}
	ys := F1(xs)
	return len(ys) + xs[0]
}
func F21(a, b int) int {
	xs := F1([]int{a, 3, b})
	xs = append(xs, 4)
	return len(xs) + xs[0]
}

type G struct {
	Members []string
	V       int
}

func (g *G) Compact() {
	sort.Strings(g.Members)
	kept := g.Members[:0]
	for i, m := range g.Members {
		if m == "" || i > 0 && len(kept) > 0 && kept[len(kept)-1] == m {
			continue
		}
		kept = append(kept, m)
	}
	g.Members = kept
	g.V++
}
func F22(a, b, c string) int {
	g := G{Members: []string{a, b, c}}
	g.Compact()
	n := g.V
	for _, m := range g.Members {
		n = n*3 + len(m)
	}
	return n
}
func F23(a, b, c string) int {
	g := G{Members: []string{a, b, c}}
	old := g.Members
	g.Compact()
	return len(old[2])
}
func F24(xs []int) int { // a sorted argument, then the old one
	sort.Ints(xs)
	kept := xs[:0]
	for _, x := range xs {
		if x > 1 {
			kept = append(kept, x)
		}
	}
	return len(kept) + len(xs)
}
func F25(xs []int) ([]int, []int) {
	ys := append([]int(nil), xs...)
	out := ys[:0]
	for _, y := range ys {
		if y > 1 {
			out = append(out, y)
		}
	}
	return ys, out
}
func F26(xs []int) ([]int, []int) {
	ys := []int{1, 2, 3}
	out := ys[:0]
	for _, y := range xs {
		if y > 1 {
			return ys, out
		}
	}
	return ys, out
}
func F27(xs []int, a int) int {
	p, q := F26(xs)
	q = append(q, a)
	return p[0]*3 + q[0]
}
func same(xs []int) []int { return xs }
func F28(a, b, c int) int {
	xs := []int{a, b, c}
	ys := same(xs)
	out := ys[:0]
	for _, y := range ys {
		if y > 1 {
			out = append(out, y)
		}
	}
	return len(out) + xs[0]
}
func F29(a, b, c int) int {
	xs := []int{a, b, c}
	sort.Slice(xs, func(i, j int) bool { return xs[i] < xs[j] })
	out := xs[:0]
	for _, y := range xs {
		if y > 1 {
			out = append(out, y)
		}
	}
	return len(out)*10 + len(xs)
}
func F30(a, b, c string) int {
	parts := strings.Split(a+","+b+","+c, ",")
	head := parts[0]
	out := parts[:0]
	for _, p := range parts {
		if p != "" && p != head {
			out = append(out, p+"!")
		}
	}
	n := 0
	for _, p := range out {
		n = n*3 + len(p)
	}
	return n
}
func F31(a, b, c string) int {
	parts := strings.Split(a+","+b+","+c, ",")
	out := parts[:0]
	for _, p := range parts {
		if p != "" && p != parts[0] {
			out = append(out, p+"!")
		}
	}
	return len(out)
}

type Row struct {
	K    string
	Vals []int
}

func sum(xs []int) int {
	n := 0
	for i, x := range xs {
		n = n*7 + x + i
	}
	return n
}
func all(rs []Row) int {
	n := 0
	for _, r := range rs {
		n = n*11 + sum(r.Vals) + len(r.K)
	}
	return n
}

// Sorting between appends.
func M1(a, b, c int) int {
	rs := []Row{{K: "b"}, {K: "a"}, {K: "c"}}
	rs[0].Vals = append(rs[0].Vals, a, b, c)
	rs[0].Vals = append(rs[0].Vals, a)
	sort.Slice(rs, func(i, j int) bool { return rs[i].K < rs[j].K })
	rs[0].Vals = append(rs[0].Vals, b)
	rs[1].Vals = append(rs[1].Vals, c)
	return all(rs)
}

// A map of rows next to the list.
func M2(ks []string) int {
	pos := map[string]int{}
	var rs []Row
	for n, k := range ks {
		i, ok := pos[k]
		if !ok {
			i = len(rs)
			pos[k] = i
			rs = append(rs, Row{K: k})
		}
		rs[i].Vals = append(rs[i].Vals, n)
	}
	return all(rs)
}

// The old list and the new one.
func M3(a, b, c int) int {
	rs := []Row{{Vals: []int{a}}}
	old := rs
	rs[0].Vals = append(rs[0].Vals, b)
	return len(old[0].Vals)*100 + len(rs[0].Vals)
}
func M4(a, b, c int) int {
	rs := []Row{{Vals: []int{a}}}
	old := append([]Row(nil), rs...)
	rs[0].Vals = append(rs[0].Vals, b)
	rs[0].Vals = append(rs[0].Vals, c)
	old[0].Vals = append(old[0].Vals, 7)
	return all(old)*100 + all(rs)
}
func M5(a, b, c int) int { // both have the grown slice
	rs := []Row{{Vals: []int{a}}}
	rs[0].Vals = append(rs[0].Vals, b)
	rs[0].Vals = append(rs[0].Vals, b)
	old := append([]Row(nil), rs...)
	rs[0].Vals = append(rs[0].Vals, c)
	old[0].Vals = append(old[0].Vals, 7)
	return all(old)*100 + all(rs)
}
func grow(r *Row, n int)     { r.Vals = append(r.Vals, n) }
func grown(r Row, n int) Row { r.Vals = append(r.Vals, n); return r }
func last(rs []Row) *Row     { return &rs[len(rs)-1] }
func M6(a, b, c int) int {
	rs := []Row{{Vals: []int{a}}, {}}
	grow(&rs[0], b)
	grow(&rs[1], c)
	grow(&rs[0], c)
	return all(rs)
}
func M7(a, b, c int) int {
	rs := []Row{{Vals: []int{a}}, {}}
	rs[0] = grown(rs[0], b)
	rs[0] = grown(rs[0], b)
	x := grown(rs[0], c)
	rs[0] = grown(rs[0], a)
	return all(rs) + sum(x.Vals)
}
func M8(a, b, c int) int {
	rs := []Row{{Vals: []int{a}}, {}}
	rs[0] = grown(rs[0], b)
	rs[0] = grown(rs[0], b)
	rs[1] = grown(rs[0], c)
	rs[0] = grown(rs[0], a)
	return all(rs)
}
func M9(xs []int, k int) int { // rows that move
	rs := []Row{{K: "x"}, {K: "y"}}
	for _, x := range xs {
		rs[x&1].Vals = append(rs[x&1].Vals, x)
		rs[0], rs[1] = rs[1], rs[0]
	}
	return all(rs)
}
func M10(xs []int) int { // a row that is copied in a loop
	rs := []Row{{K: "x"}, {K: "y"}}
	for i, x := range xs {
		rs[0].Vals = append(rs[0].Vals, x)
		if i == 2 {
			rs[1] = rs[0]
		}
		if i > 2 {
			rs[1].Vals = append(rs[1].Vals, -x)
		}
	}
	return all(rs)
}
func M11(xs []int) int { // a new slice in a row
	rs := []Row{{K: "x"}, {K: "y"}}
	for i, x := range xs {
		if i&1 == 0 {
			rs[0].Vals = nil
		}
		rs[0].Vals = append(rs[0].Vals, x)
		rs[1].Vals = append(rs[1].Vals, x)
	}
	return all(rs)
}
func M12(xs []int) int { // a slice from outside
	rs := []Row{{K: "x", Vals: xs}, {K: "y"}}
	rs[0].Vals = append(rs[0].Vals, 1)
	ys := append(xs, 2)
	return all(rs) + sum(ys)
}
func M13(rs []Row, a int) int {
	n := 0
	for i := range rs {
		ys := append(rs[i].Vals, a)
		n = n*3 + sum(ys)
	}
	return n
}
func M14(rs []Row, a int) int {
	if len(rs) < 2 {
		return 0
	}
	x := append(rs[0].Vals, a)
	y := append(rs[1].Vals, a+1)
	return sum(x)*3 + sum(y)
}
func M15(rs []Row, a int) ([]int, []Row) {
	if len(rs) < 2 {
		return nil, nil
	}
	return append(rs[0].Vals, a), rs
}
func M16(a, b int) int {
	rs := []Row{{Vals: []int{1, 2, 3}}, {}}
	rs[0].Vals = append(rs[0].Vals, 4)
	x, ss := M15(rs, a)
	ss[0].Vals = append(ss[0].Vals, b)
	return sum(x)
}
func M17(a, b int) int {
	rs := slices.Clone([]Row{{Vals: []int{1, 2, 3}}, {}})
	rs[0].Vals = append(rs[0].Vals, a)
	rs[0].Vals = append(rs[0].Vals, b)
	return all(rs)
}
func M18(s string) int {
	var rs []Row
	for _, line := range strings.Split(s, "\n") {
		if line == "" {
			continue
		}
		f := strings.Fields(line)
		if len(rs) == 0 || len(f) == 0 || rs[len(rs)-1].K != f[0] {
			rs = append(rs, Row{K: line})
		}
		r := &rs[len(rs)-1]
		r.Vals = append(r.Vals, len(line))
	}
	return all(rs)
}
func M19(xs []int) int { // The range has the old length.
	rs := []Row{{Vals: []int{0}}}
	for i, x := range xs {
		if i > 3 {
			break
		}
		for _, v := range rs[0].Vals {
			rs[0].Vals = append(rs[0].Vals, v+x)
		}
	}
	return all(rs)
}
func M20(xs []int, a int) int { // a loop that may not run
	rs := []Row{{Vals: []int{0}}}
	for _, x := range xs {
		rs[0].Vals = append(rs[0].Vals, x)
	}
	ss := rs
	rs = append(rs, Row{})
	rs[0].Vals = append(rs[0].Vals, a)
	ss[0].Vals = append(ss[0].Vals, a+1)
	return all(rs)*3 + all(ss)
}
func M21(a, b int) int {
	rs := make([]Row, 2, 8)
	ss := append(rs, Row{K: "s"})
	ss[0].Vals = append(ss[0].Vals, a)
	rs[0].Vals = append(rs[0].Vals, b)
	return all(ss)
}
func M22(xs []string) int {
	out := xs[:0]
	seen := map[string]bool{}
	for _, x := range xs {
		if !seen[x] {
			seen[x] = true
			out = append(out, x)
		}
	}
	n := 0
	for _, x := range out {
		n = n*3 + len(x)
	}
	return n
}
func M23(xs []int) int { // out moves on without the index
	out := xs[:0]
	for i := 0; i < len(xs); i++ {
		for xs[i] > 0 && len(out) < 3 {
			out = append(out, -xs[i])
		}
	}
	return sum(out)
}
func M24(xs []int) int { // two results over one input
	a, b := xs[:0], xs[:0]
	for i, x := range xs {
		if i&1 == 0 {
			a = append(a, x)
		} else {
			b = append(b, x)
		}
	}
	return sum(a)*3 + sum(b)
}
func M25(xs []int, n int) int { // starts at n
	out := xs[:0]
	for i := n; i >= 0 && i < len(xs); i++ {
		out = append(out, xs[i])
	}
	return sum(out)
}
func M26(xs, ys []int) int { // the next input
	out := xs[:0]
	for _, x := range xs {
		if x > 0 {
			out = append(out, x)
		}
	}
	for _, y := range ys {
		out = append(out, y)
	}
	return sum(out)
}
func M27(xs []int) int { // twice
	out := xs[:0]
	for _, x := range xs {
		if x > 0 {
			out = append(out, x)
		}
	}
	more := out[:0]
	for _, x := range out {
		if x&1 == 0 {
			more = append(more, x)
		}
	}
	return sum(more)
}
func M28(xs []int) int { // reads the input after the filter
	out := xs[:0]
	for _, x := range xs {
		if x > 0 {
			out = append(out, x)
		}
	}
	n := 0
	for i := range xs {
		n = n*3 + xs[i]
	}
	return n + len(out)
}
