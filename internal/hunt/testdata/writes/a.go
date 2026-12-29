// Package writes has writes to the results of calls, arrays that code slices and
// appends to, and lists in the structs of a list.
package writes

import (
	"strconv"
	"strings"
)

func SplitWrite(s string, i int) (string, int) {
	p := strings.Split(s, ",")
	if i >= 0 && i < len(p) {
		p[i] = "x"
	}
	return strings.Join(p, ";"), len(p)
}
func SplitAlias(s string) (string, string) {
	p := strings.Split(s, ",")
	q := p[:1]
	p[0] = "new"
	return q[0], p[0]
}
func SplitAlias2(s string) string {
	p := strings.Split(s, ",")
	q := p
	q[0] = "new"
	return p[0]
}

var table = []int{1, 2, 3}

func get() []int { return table }
func WriteTable(i int) int {
	t := get()
	t[1] = i
	return table[1] + get()[1]
}
func pick(xs []int) []int { return xs }
func WritePicked(xs []int) int {
	t := pick(xs)
	if len(t) > 0 {
		t[0] = 7
		return xs[0]
	}
	return 0
}
func two() ([]int, []int) { x := make([]int, 3); return x, x[:2] }
func WriteTwo(v int) int {
	a, b := two()
	a[0] = v
	return b[0]
}
func fresh(n int) ([]int, int) {
	x := make([]int, n&7)
	for i := range x {
		x[i] = i
	}
	return x, n
}
func WriteFresh(n, v int) ([]int, int) {
	a, b := fresh(n)
	if len(a) > 2 {
		a[2] = v
		a[1] += a[2]
	}
	return a, b
}

type box struct{ xs []int }

func inBox(v int) box { b := box{xs: make([]int, 2)}; b.xs[0] = v; return b }
func WriteBox(v int) (int, int) {
	b := inBox(v)
	c := b
	b.xs[0] = 9
	return b.xs[0], c.xs[0]
}
func Buf(n int64, s string) string {
	var buf [8]byte
	b := strconv.AppendInt(buf[:0], n, 10)
	b = append(b, s...)
	return string(b)
}
func BufTwice(a, b byte) (byte, byte) {
	var buf [4]byte
	x := append(buf[:0], a)
	y := append(buf[:0], b)
	return x[0], y[0]
}
func BufLoop(s string) (byte, byte) {
	var buf [4]byte
	var first []byte
	for i := 0; i < len(s); i++ {
		x := append(buf[:0], s[i])
		if i == 0 {
			first = x
		}
	}
	if first == nil {
		return 0, 0
	}
	return first[0], buf[0]
}
func BufInLoop(s string) (byte, int) {
	var first []byte
	n := 0
	for i := 0; i < len(s); i++ {
		var buf [4]byte
		x := append(buf[:0], s[i], 'a')
		n += len(x)
		if i == 0 {
			first = x
		}
	}
	if len(first) == 0 {
		return 0, n
	}
	return first[0], n
}
func BufFork(a, b int) (int, int) {
	var buf [4]int
	s := buf[:1]
	x := append(s, a)
	y := append(s, b)
	return x[1], y[1]
}
func BufWhole(i, v int) ([]int, int) {
	var buf [4]int
	s := buf[:]
	s[i&3] = v
	s[(i+1)&3]++
	return s, len(s)
}
func BufCut(n, v int) []int {
	var buf [4]int
	s := buf[:n]
	if len(s) > 0 {
		s[0] = v
	}
	return s
}
func BufRead(v int) (int, int) {
	var buf [4]int
	s := buf[:]
	s[0] = v
	return buf[0], s[0]
}
func Counts(s string) [4]int {
	var c [4]int
	for i := 0; i < len(s); i++ {
		c[s[i]&3]++
	}
	return c
}
func CountsTwo(s string) (int, int, [4]int) {
	var c [4]int
	d := c
	best := 0
	for i := 0; i < len(s); i++ {
		c[s[i]&3]++
		if c[s[i]&3] > c[best] {
			best = int(s[i] & 3)
		}
		if i == 1 {
			d = c
		}
	}
	return best, c[best], d
}
func CountsNested(xs []int) [3]int {
	var out [3]int
	for _, x := range xs {
		var seen [3]bool
		for j := 0; j < 3; j++ {
			if !seen[(x+j)&1] {
				out[j] += x
			}
			seen[(x+j)&1] = true
		}
	}
	return out
}
func Shift(xs []int) (r [3]int) {
	for _, x := range xs {
		r[0], r[1], r[2] = r[1], r[2], x
	}
	return
}
func SumArr(xs []int) int {
	var w [3]int
	for i, x := range xs {
		w[i%3] = x
	}
	t := 0
	for _, x := range w {
		t = t*2 + x
	}
	return t
}

type cfg struct {
	a, b int
	name string
	tags []string
}
type opt func(*cfg)
type out struct {
	c *cfg2
	n string
}
type cfg2 struct{ v int }

func withA(a int) opt { return func(c *cfg) { c.a = max(a, 0); c.b++ } }
func withName(s string) opt {
	return func(c *cfg) {
		if s == "" {
			return
		}
		c.name = s
		c.tags = append(c.tags, s)
	}
}
func build(os ...opt) *out {
	c := cfg{a: 1, name: "d"}
	for _, o := range os {
		o(&c)
	}
	return &out{c: &cfg2{v: c.a + c.b*100 + len(c.tags)*10000}, n: c.name}
}
func Options(a int, s string) (int, string) {
	o := build(withA(a), withName(s), withA(a+1))
	return o.c.v, o.n
}
func (c *cfg) add(n int) int { c.a += n; return c.a }
func Order(n int) (int, int, *cfg2) {
	var c cfg
	c.a = 1
	x := c.add(n) + c.a
	return x, c.add(1), &cfg2{c.a}
}
func bump(c *cfg, n int) *cfg2 {
	for i := 0; i < n; i++ {
		c.a += i
		if c.a > 10 {
			return &cfg2{c.a}
		}
	}
	return nil
}
func Bump(a, n int) (int, int) {
	c := cfg{a: a}
	r := bump(&c, n&7)
	if r == nil {
		return -1, c.a
	}
	return r.v, c.a
}

func RemoveLocal(a, b, c, i int) int {
	r := []int{a, b, c}
	r = append(r[:1], r[2:]...)
	return r[1] + len(r)
}
func RemoveTwice(a, b, c, i int) int {
	r := []int{a, b, c, 4}
	x := append(r[:1], r[2:]...)
	y := append(r[:1], r[2:]...)
	return x[1]*3 + y[1]
}
func RemoveTwo(a, b, c, i int) int {
	r := []int{a, b, c, 4}
	r = append(r[:1], r[2:]...)
	r = append(r[:1], r[2:]...)
	return r[1] + len(r)
}
func RemoveLoop(xs []int, v int) int {
	r := append([]int(nil), xs...)
	for i := 0; i < len(r); i++ {
		if r[i] == v {
			r = append(r[:i], r[i+1:]...)
			i--
		}
	}
	return len(r)
}
func RemoveArg(xs []int, v int) []int {
	for i := range xs {
		if xs[i] == v {
			return append(xs[:i], xs[i+1:]...)
		}
	}
	return xs
}

type Item struct {
	Key  string
	Tags []string
}
type Bld struct {
	Items []Item
	N     int
}

func (b *Bld) With(k string)       { b.Items = append(b.Items, Item{Key: k}) }
func (b *Bld) WithR(k string) *Bld { b.Items = append(b.Items, Item{Key: k}); return b }
func (b *Bld) Tag(i int, t string) {
	if i >= 0 && i < len(b.Items) {
		b.Items[i].Tags = append(b.Items[i].Tags, t)
	}
}
func B1(ks []string) int {
	b := &Bld{}
	for i, k := range ks {
		if i%2 == 0 {
			b.With(k)
		}
		b.Tag(len(b.Items)-1, k)
	}
	return len(b.Items)
}
func B2(ks []string) int {
	var b Bld
	for i, k := range ks {
		if i%2 == 0 {
			b.With(k)
		}
		b.Tag(len(b.Items)-1, k)
	}
	return len(b.Items)
}
func B3(ks []string) int {
	b := &Bld{}
	for _, k := range ks {
		b.With(k)
	}
	n := 0
	for _, it := range b.Items {
		n = n*3 + len(it.Key)
	}
	return n
}
func B4(ks []string) int {
	b := &Bld{}
	for _, k := range ks {
		b.WithR(k)
		b.Tag(0, k)
	}
	return len(b.Items)
}
func B5(ks []string) *Bld {
	b := &Bld{}
	for _, k := range ks {
		b.With(k)
		b.Tag(0, k)
	}
	return b
}
