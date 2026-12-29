package combined

// Lists and maps that are nil or empty after a round through helpers, fields and copies.

import (
	"errors"
	"fmt"
	"slices"
	"strings"
)

type opts struct {
	Tags []string
	Lim  []int
	M    map[string][]int
	Def  *int
	Hook func(int) int
}

var errBad = errors.New("bad")

func norm(xs []int) []int {
	if xs == nil {
		return []int{}
	}
	return xs
}
func drop(xs []int) []int {
	if len(xs) == 0 {
		return nil
	}
	return xs
}
func pickL(a, b []int) []int {
	if a != nil {
		return a
	}
	return b
}
func rest(xs []int) []int {
	if len(xs) == 0 {
		return xs
	}
	return xs[1:]
}
func addTo(m map[string][]int, k string, v int) { m[k] = append(m[k], v) }
func grow(xs *[]int, v int)                     { *xs = append(*xs, v) }
func clr(xs *[]int)                             { *xs = nil }
func cut0(xs *[]int)                            { *xs = (*xs)[:0] }

func L1(xs []int) (bool, bool, bool) { return norm(xs) == nil, drop(xs) == nil, rest(xs) == nil }
func L2(a, b []int) (int, bool)      { c := pickL(a, b); return len(c), c == nil }
func L3(a, b []int) (int, bool)      { c := pickL(drop(a), norm(b)); return len(c), c == nil }
func L7(xs []int) (bool, bool) {
	return slices.Sorted(slices.Values(xs)) == nil, slices.Collect(slices.Values(xs)) == nil
}
func L11(o opts) (int, bool, bool) {
	p := o
	if p.Lim == nil {
		p.Lim = []int{3}
	}
	if len(p.Tags) == 0 {
		p.Tags = nil
	}
	return len(p.Lim), p.Tags == nil, o.Tags == nil
}
func L12(o opts, x int) int {
	f := o.Hook
	if f == nil {
		f = func(v int) int { return v + 1 }
	}
	if o.Def != nil {
		x = *o.Def
	}
	return f(x)
}
func L15(xs []int, n int) (int, bool) {
	a := []int{}
	for _, x := range xs {
		if x == n {
			a = nil
			break
		}
		a = a[:0]
		if x > 0 {
			a = append(a, x)
		}
	}
	return len(a), a == nil
}
func L16(s string) (int, bool, bool) {
	fs := strings.Fields(s)
	ps := strings.Split(s, ",")
	return len(fs) + len(ps), fs == nil, ps == nil
}
func L17(s string) (bool, bool, bool) {
	return []byte(s) == nil, []rune(s) == nil, []byte(s)[:0] == nil
}
func L18(xs []int) (bool, bool) {
	ys := make([]int, len(xs))
	copy(ys, xs)
	zs := ys[len(ys):]
	return ys == nil, zs == nil
}
func L20(xs []int) error {
	e := fmt.Errorf("n=%d", len(xs))
	if xs == nil {
		return e
	}
	if len(xs) == 0 {
		return fmt.Errorf("empty: %w", errBad)
	}
	return nil
}
func L21(xs []int) (string, bool) {
	err := L20(xs)
	if err == nil {
		return "", false
	}
	return "got " + err.Error(), errors.Is(err, errBad)
}
func L28(ks []string) (n int) {
	g := map[string]map[int]bool{}
	for i, k := range ks {
		s, ok := g[k]
		if !ok {
			s = map[int]bool{}
			g[k] = s
		}
		s[i%3] = i%2 == 0
	}
	for _, s := range g {
		n += len(s)
		if s[1] {
			n += 10
		}
	}
	return
}
func L30(xs []int, k int) ([]int, []int) {
	var lo, hi []int
	for _, x := range xs {
		if x < k {
			lo = append(lo, x)
		} else {
			hi = append(hi, x)
		}
	}
	if hi == nil {
		hi = lo
	}
	return drop(lo), hi
}
func L31(xs []int, k int) (int, bool) {
	lo, hi := L30(xs, k)
	return len(lo)*10 + len(hi), lo == nil && hi != nil
}
func L32(xs []int) (int, bool) {
	type node struct {
		v  []int
		ok bool
	}
	ns := map[int]node{}
	for i, x := range xs {
		n := ns[x&1]
		n.v = append(n.v, i)
		n.ok = !n.ok
		ns[x&1] = n
	}
	a, b := ns[0], ns[1]
	if a.v == nil {
		a = b
	}
	return len(a.v), a.ok
}
