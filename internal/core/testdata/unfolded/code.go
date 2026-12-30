// Package unfolded has functions that make the objects they use. The test in
// unfold_test.go compares each one with the code that Vergo writes for it. A
// function whose name starts with No is one that Vergo has to refuse.
package unfolded

import (
	"context"
	"errors"
	"fmt"
	"sort"
	"strings"
	"sync"
)

type key string

type state struct {
	mu     sync.Mutex
	n      int
	name   string
	next   *state
	values map[string]any
	list   []int
	pair   pair
}

type pair struct{ a, b int }

func (p pair) swap() pair    { p.a, p.b = p.b, p.a; return p }
func (p *pair) set(a, b int) { p.a, p.b = a, b }
func (p *pair) both() (int, int) {
	return p.a, p.b
}

func (s *state) self() *state        { return s }
func (s *state) add(n int) *state    { s.n += n; return s }
func (s *state) bump() int           { s.n++; return s.n }
func (s *state) get() int            { return s.n }
func (s *state) locked(f func())     { s.mu.Lock(); defer s.mu.Unlock(); f() }
func (s *state) put(k string, v any) { s.values[k] = v }

func pick(first bool, a, b *state) *state {
	if first {
		return a
	}
	return b
}

func find(ctx context.Context) *state {
	s, ok := ctx.Value(key("s")).(*state)
	if !ok {
		panic("no state")
	}
	return s
}

// Two names of one struct.
func Aliases(n int) (int, int) {
	s := &state{n: n}
	t := s.self()
	t.n += 2
	s.n *= 3
	return s.n, t.n
}

func Copies(n int) (int, int) {
	s := state{pair: pair{n, 1}}
	p := s.pair
	s.pair.a++
	q := &s.pair
	q.b = 7
	return p.a + p.b, s.pair.a + s.pair.b
}

func Swaps(a, b int) (int, int) {
	p := &pair{a, b}
	p.a, p.b = p.b, p.a
	*p = p.swap()
	*p = pair{p.b, p.a}
	p.set(p.both())
	return p.a, p.b
}

// A pointer that depends on a branch.
func Picked(first bool, n int) (int, int, int) {
	a, b := &state{n: n}, &state{n: n + 1}
	p := pick(first, a, b)
	p.n = 100
	if n > 3 {
		p.n++
	}
	return a.n, b.n, p.n
}

func PickedTwice(x, y bool, n int) (int, int, int) {
	a, b, c := &state{n: n}, &state{n: n + 1}, &state{}
	p := pick(x, a, b)
	q := pick(y, p, c)
	q.n += 10
	r := pick(!x, q, p)
	r.n *= 2
	return a.n, b.n, c.n
}

func PickedByReturn(k string, n int) (out string, _ int) {
	s := func() *state {
		if k == "" {
			return nil
		}
		if n < 0 {
			return &state{name: "neg"}
		}
		return &state{name: k, n: n}
	}()
	if s == nil {
		return "nil", 0
	}
	return s.name, s.n
}

func PickedInSwitch(n int) int {
	var p *pair
	switch {
	case n < 0:
		p = &pair{a: 1}
	case n == 0, n == 7:
		p = &pair{b: 2}
		if n == 7 {
			break
		}
		p.a = 9
	default:
		p = &pair{3, 4}
	}
	return p.a*10 + p.b
}

func NilPointer(first bool) int {
	var p *pair
	if first {
		p = &pair{1, 2}
	}
	return p.a
}

// A context with a pointer to a struct.
func Contexts(k, v string, n int) (string, int, bool) {
	s := &state{values: map[string]any{}}
	ctx := context.WithValue(context.Background(), key("s"), s)
	ctx = context.WithValue(ctx, key("t"), n)
	ctx = context.WithValue(ctx, "s", "other")
	find(ctx).put(k, v)
	find(ctx).add(n)
	got, _ := find(ctx).values[k].(string)
	m, ok := ctx.Value(key("t")).(int)
	return got, m + s.n, ok && ctx.Value(key("missing")) == nil && ctx.Err() == nil
}

func NoState(n int) int { return find(context.WithValue(context.Background(), key("x"), n)).n }

// Interfaces with a known value.
type shape interface{ area() int }

type square struct{ side int }
type box struct {
	square
	depth int
}
type grower struct{ size int }

func (s square) area() int  { return s.side * s.side }
func (g *grower) area() int { g.size++; return g.size }

type named interface{ title() string }

func (g *grower) title() string { return "grower" }

func total(xs ...shape) (n int) {
	for i, x := range xs {
		n += (i + 1) * x.area()
	}
	return n
}

func Shapes(n int) (int, int) {
	g := &grower{n}
	var s shape = square{n}
	b := box{square{2}, 3}
	sum := total(s, g, b, g)
	if _, ok := s.(named); ok {
		sum = -1
	}
	if x, ok := shape(g).(named); ok {
		sum += len(x.title())
	}
	return sum, g.size
}

func Kinds(n int, s string) string {
	out := ""
	for _, v := range []any{n, s, nil, &pair{n, 2}, pair{1, n}, []int{n}, errors.New("x")} {
		switch x := v.(type) {
		case nil:
			out += "nil,"
		case int, bool:
			out += fmt.Sprint(x) + ","
		case string:
			out += x + ","
		case *pair:
			x.a++
			out += fmt.Sprint(x.a) + ","
		case fmt.Stringer:
			out += "stringer,"
		case pair:
			out += fmt.Sprint(x.a+x.b) + ","
		default:
			out += "other,"
		}
	}
	return out
}

func NilShape(some bool) int {
	var s shape
	if some {
		s = square{2}
	}
	return s.area()
}

// Functions as values.
type option func(*state)

func withName(name string) option { return func(s *state) { s.name += name } }
func withN(n int) option {
	return func(s *state) {
		if n < 0 {
			return
		}
		s.n = n
	}
}

func build(opts ...option) *state {
	s := &state{name: "-", n: 5}
	for _, o := range opts {
		o(s)
	}
	return s
}

func Options(a, b string, n int) (string, int) {
	s := build(withName(a), withN(n), withName(b))
	return s.name, s.n
}

func Closures(n int) (int, int) {
	count := 0
	inc := func(by int) int { count += by; return count }
	x := inc(n)
	count *= 2
	y := inc(1)
	return x*100 + y, count
}

func ClosureList(n int) int {
	var fs []func() int
	for _, k := range []*pair{{1, n}, {2, n}, {3, n}} {
		fs = append(fs, func() int { k.a++; return k.a * k.b })
	}
	sum := 0
	for i, f := range fs {
		if i == 1 && n == 4 {
			continue
		}
		sum += f() + f()
	}
	return sum
}

func MethodValue(n int) int {
	s := &state{n: n}
	add := s.add
	p := pair{n, 1}
	swap := p.swap
	p.a = 50
	add(1)
	s = &state{n: 1000}
	return add(2).n*1000 + swap().b + s.n
}

func Locked(n int) int {
	s := &state{n: n}
	s.locked(func() { s.n += 3 })
	s.locked(func() { s.n *= 2 })
	return s.n
}

// Deferred calls.
func deferred(s *state, n int) (out int) {
	defer func() { out += s.n }()
	defer s.add(n)
	s.n = 10
	if n == 3 {
		return 1
	}
	s.n = 20
	return s.n
}

func Deferred(n int) (int, int) {
	s := &state{}
	return deferred(s, n), 0 * n
}

func Once(n int) int {
	var once sync.Once
	s := &state{}
	for i := 0; i < 1; i++ {
		s.n = i
	}
	f := func() { s.n += n }
	once.Do(f)
	once.Do(f)
	return s.n
}

// Loops.
func Loops(xs []int, stop int) (int, int, string) {
	s := &state{}
	last := &pair{}
outer:
	for i, x := range xs {
		s.n += x
		last.a = i
		for j := 0; j < 3; j++ {
			if j == x {
				continue outer
			}
			if s.n > stop {
				break outer
			}
			last.b++
		}
		s.name += "."
	}
	return s.n, last.a*100 + last.b, s.name
}

func ReturnInLoop(xs []int, want int) (int, bool) {
	s := &state{list: xs}
	i, ok := func() (int, bool) {
		for i, x := range s.list {
			s.n++
			if x == want {
				return i, true
			}
		}
		return -1, false
	}()
	return i*1000 + s.n, ok
}

func FreshInLoop(xs []int) int {
	sum := 0
	for _, x := range xs {
		p := &pair{b: x}
		p.a += x
		q := p
		q.a++
		sum += p.a * p.b
	}
	return sum
}

func BranchInLoop(xs []int) int {
	a, b := &state{}, &state{}
	for _, x := range xs {
		p := pick(x > 0, a, b)
		p.n += x
	}
	return a.n*1000 + b.n
}

func While(n int) (int, int) {
	s := &state{n: n % 17}
	steps := 0
	for s.n > 0 && s.bump() < 20 {
		steps++
	}
	return s.n, steps
}

func NoMovingPointer(xs []int) int {
	p := &state{}
	for _, x := range xs {
		q := &state{n: x}
		q.next = p
		p = q
	}
	return p.n
}

func NoLoopVariable(n int) int {
	var p *int
	for i := 0; i < n%5; i++ {
		p = &i
	}
	if p == nil {
		return -1
	}
	return *p
}

// The order of operands.
func Calls(n int) (int, int) {
	s := &state{n: n}
	x := s.bump()*10 + s.bump()
	return x, s.add(1).add(2).n
}

func Sides(n int) (bool, bool, int) {
	s := &state{n: n % 3}
	a := s.bump() > 1 && s.bump() > 2
	b := s.bump() > 3 || s.bump() > 4
	return a, b, s.n
}

func NoOpenOrder(n int) int {
	s := &state{n: n}
	return s.n + s.bump()
}

func NoOpenElement(xs []int) int {
	ys := append([]int{1}, xs...)
	set := func() int { ys[0] = 9; return 1 }
	return ys[0] + set()
}

func setFirst(m map[string]int) int { m["a"] = 5; return 1 }

func NoOpenMap(n int) int {
	m := map[string]int{"a": n}
	return m["a"] + setFirst(m)
}

func NoOpenAssign(n int) int {
	s := &state{n: n}
	s.n += s.bump()
	return s.n
}

// Slices, arrays and maps.
func Slices(xs []int, n int) (int, int, int) {
	s := &state{list: []int{n}}
	t := s.self()
	t.list = append(t.list, xs...)
	u := s.list
	s.list = append(s.list, 4)
	u[0] = 8
	return s.list[0], len(s.list), len(u)
}

func Arrays(n int) (int, int, int) {
	a := [3]int{n, 1, 2}
	b := a
	a[0]++
	s := a[:2]
	s[1] = 40
	c := a
	s[0] = -1
	return a[0]*100 + a[1], b[0]*100 + b[1], c[0]*100 + c[1]
}

func Maps(k string, n int) (int, int, bool) {
	s := &state{values: map[string]any{"x": 1}}
	m := s.values
	m[k] = n
	delete(s.values, "x")
	v, ok := s.values[k]
	i, _ := v.(int)
	return len(m), i, ok
}

func SortedKeys(m map[string]int) string {
	s := &state{values: map[string]any{}}
	for k, v := range m {
		s.put(k, v)
	}
	var keys []string
	for k := range s.values {
		keys = append(keys, k)
	}
	sort.Strings(keys)
	return strings.Join(keys, "/")
}

func SortedBy(xs []int, desc bool) []int {
	s := &state{list: append([]int(nil), xs...)}
	sort.Slice(s.list, func(i, j int) bool {
		if desc {
			return s.list[i] > s.list[j]
		}
		return s.list[i] < s.list[j]
	})
	return s.list
}

func NilMap(n int) int {
	s := &state{}
	if n > 2 {
		s.put("a", n)
	}
	return len(s.values)
}

func Text(k string) string {
	var b strings.Builder
	w := &b
	w.WriteString(k)
	b.WriteByte('!')
	return w.String() + b.String()
}

func Linked(n int) (int, bool) {
	c := &state{n: n}
	a := &state{next: &state{next: c}}
	a.next.next.n++
	sum := 0
	for i := 0; i < 1; i++ {
		sum += a.next.next.n
	}
	return sum + c.n, a.next.next.next == nil && a.next.next == c && a != c
}

func Fields(a, b int) (int, int) {
	s := &state{pair: pair{a, b}}
	p := &s.pair.a
	*p += 5
	x := &s.n
	*x = s.pair.a
	s.pair = pair{b: *p}
	return *p, *x + s.pair.b
}

func Shadow(n int) int {
	x := n
	if x := x + 1; x > 3 {
		x++
		n = x
	} else {
		n = x * 2
	}
	{
		x := &x
		*x += 10
	}
	return n*100 + x
}

func Numbers(a int8, b uint8, c uint) (int8, uint8, int, float64) {
	s := struct {
		x int8
		y uint8
		f float64
	}{a, b, 1.0 / 3}
	s.x += 100
	s.y -= 200
	s.x *= 3
	s.y <<= c % 10
	s.f *= float64(a)
	return -s.x, ^s.y, int(s.x) / (int(b) + 1), s.f + 0.1
}

func Division(a, b int) int {
	s := &pair{a, b}
	s.a /= s.b
	return s.a % 7
}

func Strings(s string, i int) (string, byte) {
	x := &state{name: s + "\xff\"é\n"}
	return x.name[1:] + strings.ToUpper(x.name), x.name[i]
}

func Errors(n int) (string, bool) {
	fail := func(n int) error {
		if n > 3 {
			return fmt.Errorf("big %d", n)
		}
		return nil
	}
	s := &state{}
	if err := fail(n); err != nil {
		s.name = err.Error()
		return s.name, true
	}
	return "", fail(n) == nil
}

func NoRecover(n int) (out int) {
	s := &state{}
	defer func() {
		if recover() != nil {
			out = 7
		}
	}()
	s.next.n = n
	return 1
}

func NoSecondLock(n int) int {
	s := &state{n: n}
	s.locked(func() { s.locked(func() { s.n++ }) })
	return s.n
}

func NoAppendTwice(n int) int {
	fs := []func() int{func() int { return 1 }}
	fs = append(fs, func() int { return n })
	fs = append(fs, func() int { return 2 })
	a := append(fs, func() int { return 3 })
	b := append(fs, func() int { return 4 })
	return a[3]()*10 + b[3]()
}

func NoRecursion(n int) int {
	var fact func(n int, s *state) int
	fact = func(n int, s *state) int {
		if n <= 1 {
			return s.n
		}
		return n * fact(n-1, s)
	}
	return fact(n%5, &state{n: 1})
}

func NoGoto(n int) int {
	s := &state{n: n}
again:
	if s.n > 10 {
		s.n -= 7
		goto again
	}
	return s.n
}

func Labels(n int) int {
	s := &state{}
	for i := range 4 {
		switch {
		case i == n%4:
			continue
		case i == 3:
			break
		default:
			s.n += i
		}
		s.n += 100
	}
	return s.n
}

func Embedded(n int) int {
	type inner struct{ *state }
	type outer struct {
		inner
		extra int
	}
	o := outer{inner{&state{n: n}}, 2}
	o.add(3)
	o.n++
	p := o
	p.n *= 2
	p.extra = 9
	return o.get()*10 + o.extra
}
