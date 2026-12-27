// Package x has structs that hold functions. Most are accepted.
package x

type box struct{ v, lo, hi int }
type opt struct{ apply func(*box) }

func rng(lo, hi int) opt { return opt{apply: func(b *box) { b.lo, b.hi = lo, hi }} }
func clamp(n int) opt {
	n = max(n, 0)
	return opt{func(b *box) {
		n++
		b.v = n
	}}
}
func mk(v int, opts ...opt) box {
	b := box{v: v}
	for _, o := range opts {
		if o.apply != nil {
			o.apply(&b)
		}
	}
	return b
}
func Box(v, a int) (int, int, int) {
	b := mk(v, rng(a, v), opt{}, rng(v+1, a))
	return b.v, b.lo, b.hi
}
func Box2(v int) int { b := mk(v, clamp(v), clamp(v+2)); return b.v }
func Box3(v int) int {
	opts := []opt{rng(v, 1)}
	if len(opts) > 0 {
		b := mk(v, opts...)
		return b.lo
	}
	return 0
}

type loader func() error
type entry struct {
	load loader
	key  string
	n    int
}

func mkl() loader { return func() error { return nil } }
func Load(x int) bool {
	e := entry{load: mkl()}
	return e.load != nil && x == 0
}
func Load2(x int, s string) (string, int, bool) {
	e := entry{mkl(), s + "a", x * 2}
	x++
	s = "z"
	err := e.load()
	return e.key, e.n, err == nil
}

type job struct {
	run func(int) int
	at  int
}

func offset(a int) func(int) int { return func(x int) int { return a*10 + x } }
func Kept(x int) int {
	j := job{run: offset(1), at: x}
	return j.run(j.at)
}
func (j job) twice() int { return j.run(j.run(j.at)) }
func Method(x int) int   { return job{at: x, run: offset(2)}.twice() }
func Changed(x int) int {
	j := job{run: offset(1), at: x}
	j.at++
	return j.run(j.at)
}
func use(j job, k int) int { return j.run(k) + j.at }
func Passed(x int) int {
	n := x
	j := job{run: func(y int) int { n += y; return n }, at: n}
	a := use(j, 3)
	return a*100 + use(j, 5) + n
}

type step struct {
	name string
	f    func(int) int
}

func Table(x int) (int, string) {
	name := ""
	for i, s := range []step{{"a", offset(1)}, {"b", nil}, {"c", func(y int) int { return y * y }}} {
		if s.f == nil {
			continue
		}
		x = s.f(x) + i
		name += s.name
		if x > 1000 {
			break
		}
	}
	return x, name
}
func Nil(x int) bool { return offset(x) != nil }
func Unused(x int) int {
	j := job{at: x}
	j.at += 2
	return j.at
}

type Option struct{ f func(*box) }

func (o Option) apply(b *box) {
	if o.f != nil {
		o.f(b)
	}
}
func Lo(n int) Option { return Option{func(b *box) { b.lo += n }} }
func Hi(n int) Option {
	if n < 0 {
		return Option{}
	}
	return Option{func(b *box) { b.hi = n }}
}
func build(opts ...Option) (b box) {
	for _, o := range opts {
		o.apply(&b)
	}
	return
}
func Build(n int) (int, int)  { b := build(Lo(n), Lo(3), Option{}); return b.lo, b.hi }
func Build2(n int) (int, int) { b := build(Lo(n), Hi(n)); return b.lo, b.hi }

type rule struct {
	name string
	ok   func(string) bool
	min  int
}

func (r rule) check(s string) bool { return len(s) >= r.min && r.ok(s) }
func notEmpty(s string) bool       { return s != "" }

var rules = []rule{{"a", notEmpty, 2}, {name: "b", ok: func(s string) bool { return s[0] == 'b' }}}

func firstFail(s string, rs []rule) string {
	for _, r := range rs {
		if !r.check(s) {
			return r.name
		}
	}
	return ""
}
func Fail(s string, n int) string {
	return firstFail(s, []rule{{"a", notEmpty, n}, {name: "b", ok: func(s string) bool { return s[0] == 'b' }}})
}
func Fail2(s string) string { return firstFail(s, rules) }
func Swap(x int) (int, int) {
	p, q := job{offset(1), x}, job{offset(2), x + 1}
	return p.run(q.at), q.run(p.at)
}
func Alias(x int) int {
	at := x
	j := job{offset(at), at}
	at = 7
	return j.run(j.at) + at
}
func Loop(xs []int) int {
	t := 0
	for i, x := range xs {
		j := job{run: func(y int) int { return y + x*i }, at: t}
		t = j.run(j.at)
	}
	return t
}
func Slice(xs []int) int {
	type view struct {
		get func(int) int
		xs  []int
	}
	v := view{func(i int) int { return xs[i] }, xs}
	t := 0
	for i := range v.xs {
		t += v.get(i)
	}
	return t
}
