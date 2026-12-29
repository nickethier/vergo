package combined

// Functions that change lists, maps and arrays in the fields of one struct.

import (
	"errors"
	"maps"
	"slices"
	"strings"
)

type bx struct {
	Xs  []int
	M   map[string]int
	N   int
	Sub sb
	Arr [3]int
	Ps  []pp
	F   func(int) int
}
type sb struct {
	Ys []int
	V  int
	In map[string][]int
}
type pp struct {
	A, B int
	Zs   []int
}

func (b *bx) addX(x int) int { b.Xs = append(b.Xs, x); return len(b.Xs) }
func (b *bx) setP(i, v int)  { b.Ps[i].A = v }
func (b *bx) zs(i, v int)    { b.Ps[i].Zs = append(b.Ps[i].Zs, v) }
func (b *bx) put(k string, v int) {
	if b.M == nil {
		b.M = map[string]int{}
	}
	b.M[k] = v
}
func (b *bx) in(k string, v int) {
	if b.Sub.In == nil {
		b.Sub.In = map[string][]int{}
	}
	b.Sub.In[k] = append(b.Sub.In[k], v)
}
func (b bx) val() int { b.N++; b.Arr[1] = 4; return b.N + b.Arr[1] }
func (b *bx) first() *pp {
	if len(b.Ps) == 0 {
		return nil
	}
	return &b.Ps[0]
}
func (b *bx) clear() { *b = bx{N: b.N} }

func E1(x int) int {
	b := &bx{}
	b.addX(x)
	b.addX(b.addX(5))
	return b.Xs[0]*100 + b.Xs[1]*10 + b.Xs[2]
}
func E2(x int) int {
	b := &bx{Ps: []pp{{A: x}, {A: 2}}}
	b.setP(0, 7)
	q := b.Ps[0]
	b.setP(0, 8)
	return q.A*10 + b.Ps[0].A
}
func E5(x int) int {
	b := &bx{Ps: []pp{{A: x}}}
	b.zs(0, 3)
	b.zs(0, x)
	return len(b.Ps[0].Zs)*10 + b.Ps[0].Zs[1]
}
func E6(x int) int { b := &bx{}; b.put("a", x); c := b.M["a"]; b.put("a", 9); return c*10 + b.M["a"] }
func E7(x int) int {
	b := &bx{}
	b.in("a", x)
	b.in("a", 4)
	b.in("b", 1)
	return len(b.Sub.In["a"])*100 + b.Sub.In["a"][0]*10 + len(b.Sub.In)
}
func E8(x int) int { b := bx{N: x}; v := b.val(); return v*10 + b.N + b.Arr[1] }
func E9(x int) int { b := &bx{N: x, Xs: []int{1}}; b.clear(); return b.N*10 + len(b.Xs) }
func E10(x int) int {
	b := &bx{Arr: [3]int{x, 2, 3}}
	a := b.Arr
	b.Arr[0] = 9
	b.Arr[x&1]++
	return a[0]*100 + b.Arr[0]*10 + b.Arr[1]
}
func E11(x int) int {
	b := &bx{Arr: [3]int{x, 2, 3}}
	for i := range b.Arr {
		b.Arr[i] += b.Arr[0]
	}
	return b.Arr[0]*100 + b.Arr[1]*10 + b.Arr[2]
}
func E12(x int) int {
	b := &bx{Arr: [3]int{x, 2, 3}}
	for i, v := range b.Arr {
		b.Arr[2] = 10
		b.Arr[i] += v
	}
	return b.Arr[0]*100 + b.Arr[1]*10 + b.Arr[2]
}
func E13(xs []int) int {
	b := &bx{Xs: xs}
	for i, v := range b.Xs {
		if i == 0 {
			b.Xs = append(b.Xs, v)
		}
		b.N += v
	}
	return b.N*10 + len(b.Xs)
}
func E14(xs []int) int {
	b := &bx{}
	for _, v := range xs {
		b.Ps = append(b.Ps, pp{A: v})
	}
	for i := range b.Ps {
		b.Ps[i].A += b.Ps[0].A
	}
	n := 0
	for _, p := range b.Ps {
		n = n*3 + p.A
	}
	return n
}
func E15(xs []int) int {
	b := &bx{}
	for _, v := range xs {
		b.Ps = append(b.Ps, pp{A: v})
	}
	for i, p := range b.Ps {
		if i+1 < len(b.Ps) {
			b.Ps[i+1].A = p.A
		}
	}
	n := 0
	for _, p := range b.Ps {
		n = n*3 + p.A
	}
	return n
}
func E16(xs []int) int {
	b := &bx{}
	for _, v := range xs {
		b.Ps = append(b.Ps, pp{A: v})
	}
	for i := range b.Ps {
		p := &b.Ps[i]
		p.B = p.A
		p.A = i
	}
	n := 0
	for _, p := range b.Ps {
		n = n*3 + p.A - p.B
	}
	return n
}
func E19(x int) int {
	b := bx{M: map[string]int{"a": x}}
	c := maps.Clone(b.M)
	c["a"]++
	b.M["a"] += 5
	return c["a"]*10 + b.M["a"]
}
func E22(x int) int {
	m := map[string]bx{}
	for i := range 3 {
		b := m["a"]
		b.Xs = append(b.Xs, i+x)
		b.N += len(b.Xs)
		m["a"] = b
	}
	return m["a"].N*10 + m["a"].Xs[2]
}
func sum(xs []int) (n int) {
	for i, x := range xs {
		n += x * (i + 1)
	}
	return
}

var errX = errors.New("x")

type res struct {
	Err  error
	Xs   []int
	Next func() res
}

func E30(xs []int) (int, bool) {
	r := res{Xs: xs}
	if len(xs) == 0 {
		r.Err = errX
	}
	q := r
	q.Err = nil
	return len(q.Xs), errors.Is(r.Err, errX)
}
func E31(s string) (int, bool) {
	m := map[string]res{}
	for _, w := range strings.Fields(s) {
		r := m[w]
		r.Xs = append(r.Xs, len(w))
		if len(r.Xs) > 1 {
			r.Err = errX
		}
		m[w] = r
	}
	return len(m), m["a"].Err != nil
}
func E32(xs []int) int {
	a, b := xs, xs
	if len(xs) > 1 {
		a = append([]int{5}, xs...)
		b = a[1:]
	}
	return sum(a)*3 + sum(b)
}
func E35(b bx) (int, bool) {
	c := b
	if c.Xs == nil {
		c.Xs = []int{1}
	}
	if c.M == nil {
		c.M = map[string]int{"a": 1}
	}
	return len(c.Xs) + len(c.M), b.Xs == nil
}
func E36(b bx) bx {
	b.Ps = slices.Clone(b.Ps)
	for i := range b.Ps {
		b.Ps[i].B++
	}
	return b
}
func E37(b bx, i int) bx {
	p := b.Ps[i]
	p.A, p.B = p.B, p.A
	b.Ps = slices.Clone(b.Ps)
	b.Ps[i] = p
	return b
}
func E38(p *bx, x int) int { p.N += x; p.Arr[x&1] = p.N; q := *p; q.N = 0; return p.N*3 + q.Arr[0] }
func E39(p *bx, x int) int { p.Ps = append(p.Ps, pp{A: x}); p.Ps[0].A++; return p.Ps[len(p.Ps)-1].A }
func E40(p *bx, x int) (int, bool) {
	old := p.Xs
	p.Xs = nil
	p.addX(x)
	return len(old)*10 + len(p.Xs), old == nil
}
func E41(p, q *bx, x int) int { p.N = x; q.N = x + 1; return p.N*10 + q.N }
func E42(p *bx) int {
	for i := range p.Xs {
		p.Xs[i]++
	}
	p.Xs = p.Xs[:0]
	for i := range 3 {
		p.Xs = append(p.Xs, i)
	}
	return sum(p.Xs)
}
