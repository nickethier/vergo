package unfolded

import (
	"bytes"
	"cmp"
	"context"
	"errors"
	"fmt"
	"io"
	"maps"
	"math"
	"os"
	"slices"
	"sort"
	"strconv"
	"strings"
	"sync"
	"sync/atomic"
	"time"
	"unicode/utf8"
)

type keyA string
type flag bool
type pairA struct{ a, b int }
type stateA struct {
	mu     sync.Mutex
	n      int
	name   string
	next   *stateA
	values map[string]any
	list   []int
	pairA  pairA
}

func (s *stateA) bump() int      { s.n++; return s.n }
func (p pairA) plus(n int) int   { return p.a*100 + n }
func (s *stateA) plus(n int) int { return s.n*100 + n }

func NoListWrite(n int) int {
	a, b, c := &pairA{a: n}, &pairA{a: 2}, &pairA{a: 3}
	ps := []*pairA{a, b}
	ps[0] = c
	return ps[0].a*100 + ps[1].a
}

func NoListSwap(n int) int {
	ps := []*pairA{{a: n}, {a: 2}}
	ps[0], ps[1] = ps[1], ps[0]
	return ps[0].a*100 + ps[1].a
}

type node struct {
	n    int
	next *pairA
}

func NoListField(n int) int {
	p := &pairA{a: 1}
	ns := []node{{1, p}, {2, p}}
	ns[1].n = n
	return ns[1].n
}

func NoListAddr(n int) int {
	p := &pairA{a: 1}
	ns := []node{{1, p}, {2, p}}
	q := &ns[1]
	q.n = n
	return ns[1].n
}

func way(n int, a, b *pairA) *pairA {
	x := 0
	switch {
	case n == 0:
		return a
	case n == 1:
		x = 5
	}
	b.b += x
	return b
}
func SwitchReturn(n int) (int, int, int, int) {
	a, b := &pairA{a: 1}, &pairA{a: 2}
	p := way(n, a, b)
	p.a = n + 100
	return a.a, b.a, a.b, b.b
}

func SwitchReturnTwo(n, m int) (int, int) {
	a, b := &pairA{a: 1}, &pairA{a: 2}
	p := func() *pairA {
		for _, q := range []*pairA{a, b} {
			if n > q.a {
				return q
			}
			m++
		}
		return &pairA{}
	}()
	p.a = m
	return a.a, b.a
}

func NoEscapedResult(n int) int {
	var p *int
	f := func() (r int) { p = &r; return n }
	set := func() int { *p = 50; return 1 }
	return f()*100 + set()
}

func NoMinusZero(n int) (float64, int) {
	x := 0.0
	y := -x
	return y, n
}
func NoMinusZeroMul(n int) (float64, float64) {
	x, y := 0.0, -1.0
	z := x * y
	return z, float64(n)
}
func negate(x float64) float64 { return -x }

func NamedAnd(n int) (string, int) {
	f := flag(n > 3)
	var x any = f && n > 5
	return fmt.Sprintf("%T", x), n
}
func NamedAnd2(n int) (bool, int) {
	f := flag(n > 3)
	var x any = f && n > 5
	_, ok := x.(flag)
	return ok, n
}
func NamedNot(n int) (bool, int) {
	var f flag
	var x any = !f
	_, ok := x.(flag)
	return ok, n
}

func NoMovedPointer(n int) int {
	a, b := &pairA{a: n}, &pairA{a: 7}
	p := a
	move := func() int { p = b; return 1 }
	return p.a + move()
}
func NoMovedPointerStore(n int) (int, int) {
	a, b := &pairA{a: n}, &pairA{a: 7}
	p := a
	move := func() int { p = b; return 1 }
	p.a = move()
	return a.a, b.a
}
func NoMovedReceiver(n int) int {
	a, b := &stateA{n: n}, &stateA{n: 7}
	p := a
	move := func() int { p = b; return 1 }
	return p.plus(move())
}
func NoMovedValueReceiver(n int) int {
	a := pairA{a: n}
	set := func() int { a.a = 9; return 1 }
	return a.plus(set())
}
func NoDivThenSet(n, m int) int {
	s := &pairA{n, m}
	set := func() int { s.a = 100; return 1 }
	return s.a/s.b + set()
}
func NoIndexThenSet(xs []int, n int) int {
	i := 0
	set := func() int { i = 1; return 1 }
	return xs[i]*10 + set()
}
func NoAssertThenSet(n int, xs []int) int {
	m := map[string]any{"a": n}
	v := m["a"]
	set := func() int { v = 100; return 1 }
	return v.(int)*10 + set()
}
func NoLenThenSet(n int) int {
	m := map[string]int{"a": n}
	set := func() int { m = map[string]int{}; return 1 }
	return len(m)*10 + set()
}

func two(x [2]int, y int) int { return x[0]*10 + y }
func NoArrayThenSet(n int) int {
	a := [2]int{n, 1}
	set := func() int { s := a[:]; s[0] = 9; return 1 }
	return two(a, set())
}
func NoArrayWhole(n int) int {
	a := [2]int{n, 1}
	s := a[:]
	set := func() int { a = [2]int{9, 9}; return 1 }
	return s[0]*10 + set()
}
func NoDeferOrder(n int) (out int) {
	s := &stateA{n: n}
	add := func(a, b int) { out = a*100 + b }
	defer add(s.n, s.bump())
	return 1
}

func ArrayPointer(xs []int) int {
	p := (*[2]int)(xs)
	_ = p
	return len(xs)
}
func EqualAny(n int) int {
	m := map[string]any{"a": []int{1}, "b": []int{1}}
	if n > 3 {
		m["a"] = 1
	}
	same := m["a"] == m["b"]
	_ = same
	return n
}
func EqualAnyBranch(n int) int {
	m := map[string]any{"a": []int{1}, "b": []int{1}}
	if n > 3 {
		m["a"] = 1
	}
	if m["a"] == m["b"] {
	}
	return n
}

func NoNilArrayRange(n int) int {
	var p *[3]int
	for range p {
		n++
	}
	return n
}
func NilArrayLen(n int) int {
	f := func() *[3]int { return nil }
	return n + len(f())
}
func NilFuncRange(n int) int {
	var f func(func(int) bool)
	if n > 3 {
		return n
	}
	for range f {
		n++
	}
	return n
}
func NilMapDelete(n int) int {
	var m map[any]int
	if n > 3 {
		return n
	}
	delete(m, []int{1})
	return n
}
func NilParent(n int) int {
	m := map[string]context.Context{}
	if n > 3 {
		m["a"] = context.Background()
	}
	c := context.WithValue(m["a"], keyA("a"), n)
	return c.Value(keyA("a")).(int)
}

func NoKeptBySlices(n int) int {
	k := 1
	fs := slices.Insert([]func() int(nil), 0, func() int { return k })
	k = 2
	return fs[0]()*100 + n
}
func NoKeptBySeq(s string) []string {
	r := 'a'
	it := strings.FieldsFuncSeq(s, func(x rune) bool { return x == r })
	r = 's'
	return slices.Collect(it)
}

var saved func() int

func keep(f func() int) int { saved = f; return 0 }

func NoKeptByUnknown(n int) int {
	k := 1
	m := map[string]func(func() int) int{"a": keep}
	m["a"](func() int { return k })
	k = 2
	return saved()*100 + n
}

var limit = 3
var totalA int

func getLimit() int { return limit }

func SameName(n int) (limit int) {
	for i := 0; i < 2; i++ {
		limit += n
	}
	return limit*10 + getLimit()
}
func GlobalBox(n int) int {
	totalA = n
	var v any = totalA
	totalA = 100
	return v.(int)
}
func GlobalSwap(n int) (int, int) {
	totalA = n
	x := 5
	totalA, x = x, totalA
	return totalA, x
}
func GlobalDefer(n int) (out int) {
	totalA = n
	defer func(k int) { out = k }(totalA)
	totalA = 100
	return 1
}

func NoLoopArray(n int) int {
	var ss [][]int
	var p *[2]int
	i := n % 3
	for {
		var a [2]int
		a[0] = i
		ss = append(ss, a[:])
		i++
		if i > 4 {
			p = &a
			break
		}
	}
	(*p)[1] = 7
	return ss[0][0]*100 + ss[0][1]*10 + ss[1][0]
}

func swapped(n, m int) bool {
	q, r, t := n, m, n+m
	q, r = r, q
	t, q = q, t
	q, t = t, q
	return t > q+r
}
func TryNames(n, m int) (bool, bool) {
	x := n > 0 && swapped(n, m)
	y := n < 0 || swapped(m, n)
	return x, y
}

type tt struct{ t, ok, u int }

func work(n int, s *tt) bool {
	x := n / 3
	t := x + 1
	ok := n
	s.t, s.ok = t, ok
	t, ok = ok, t
	t, ok = ok, t+1
	s.u += t*10 + ok
	return s.u%2 == 0
}
func TryNames2(n, m int) (bool, int, int) {
	s := &tt{}
	x := n != 0 && work(n, s) && work(m, s)
	y := n != 5 || work(m, s) || work(n, s)
	return x && y, s.u, s.t
}

func Lits(n int) (int, int) {
	var b bytes.Buffer
	w := io.Writer(&b)
	fmt.Fprintf(w, "%d", n)
	l := b.Len()
	io.WriteString(&b, "xx")
	return l, b.Len()
}

func Iter(m map[string]int, n int) int {
	s := &stateA{n: n}
	for _, k := range slices.Sorted(maps.Keys(m)) {
		s.n += len(k)
	}
	return s.n
}

func Buffers(n int) string {
	buf := []byte("abcdef")
	x := string(buf[:2])
	out := strconv.AppendInt(buf[:0], int64(n%7), 10)
	return x + string(out) + string(buf)
}

func ReadUnlock(n int) int {
	var once sync.Once
	s := &stateA{n: n}
	once.Do(func() { s.n++ })
	return s.n
}

func IsNil(xs []int) (bool, bool) {
	s := &stateA{list: xs}
	if len(xs) > 2 {
		s.list = nil
	}
	return s.list != nil, s.list == nil
}

func SharedReturn(n int) ([]int, []int) {
	s := []int{n}
	return s, s
}

type empty struct{ x struct{} }

func NoZeroSize(n int) (bool, int) {
	a, b := new([0]int), new([0]int)
	return a == b, n
}
func NoZeroSize2(n int) (bool, int) {
	a, b := new(empty), new(empty)
	return a == b, n
}

type Point struct {
	X, Y int
	Tags [2]int
	List []int
}
type Tree struct {
	N    int
	L, R *Tree
	P    Point
}
type keyB string
type other string
type pairB struct{ a, b int }
type counter int
type ints []int
type table map[string]int
type stateB struct {
	mu   sync.RWMutex
	once sync.Once
	n    int
	pairB
	ptr  *pairB
	arr  [3]int
	arrs [2]pairB
	any  any
	b    strings.Builder
	fn   func(int) int
	err  error
}
type getter interface{ get() int }
type wrap struct {
	getter
	k int
}

func (c *counter) inc() int { *c++; return int(*c) }
func (c counter) get() int  { return int(c) }
func (x ints) set(v int)    { x[0] = v }
func (x ints) sum() (n int) {
	for _, v := range x {
		n += v
	}
	return
}
func (x *ints) push(v int)        { *x = append(*x, v) }
func (t table) add(k string)      { t[k]++ }
func (p *pairB) get() int         { p.a++; return p.a*10 + p.b }
func (p pairB) sum() int          { return p.a + p.b }
func (p pairB) moved(n int) pairB { p.a += n; return p }
func (s *stateB) self() *stateB   { return s }

func PointArg(p Point) (int, int, int) {
	q := p
	q.X++
	q.Tags[0] = 5
	r := &p
	r.Y = 3
	r.Tags[1]++
	return p.X + p.Y, q.X + q.Tags[0] + q.Y, p.Tags[0] ^ p.Tags[1]
}
func PointList(p Point) (int, int) {
	q := p
	q.List = append(q.List, 1)
	if len(p.List) > 0 {
		q.List[0] = 7
		return p.List[0], q.List[0]
	}
	return len(p.List), len(q.List)
}
func Trees(t, u *Tree) (int, int) {
	t.N = 5
	u.N = 6
	t.P = u.P
	t.P.X++
	t.P.Tags[1] = 9
	p := &t.P
	p.Y = 4
	x := *t
	x.N++
	return t.N + t.P.Y, x.N*100 + u.P.X - t.P.X
}
func TreeWalk(t *Tree) (int, int) {
	s := &stateB{}
	for n := 0; t != nil && n < 5; n++ {
		s.n += t.N
		s.a++
		if t.L != nil && t.N%2 == 0 {
			t = t.L
			continue
		}
		t = t.R
	}
	return s.n, s.a
}
func Same(t *Tree) (bool, bool) {
	s := &stateB{any: t}
	u, ok := s.any.(*Tree)
	u.N++
	return u == t && u.N == t.N, ok
}
func DoublePointer(n int) (int, int) {
	a, b := &pairB{a: n}, &pairB{b: n}
	p := a
	pp := &p
	(*pp).b = 4
	*pp = b
	p.a = 9
	(**pp).b++
	return a.a*10 + a.b, b.a*10 + b.b
}
func Counters(n int) (int, int, int) {
	c := counter(n)
	d := c
	f := c.inc
	g := c.get
	x := f()
	y := f()
	return x*100 + y, g(), int(d) + c.get()
}
func NamedMaps(k string) int {
	t := table{}
	u := t
	t.add(k)
	u.add(k)
	u.add("a")
	return len(t)*10 + t[k]
}
func EmbeddedInterface(n int) (int, int) {
	p := &pairB{n, 1}
	w := wrap{p, 2}
	v := w
	v.k++
	x := w.get()
	y := v.get()
	return x*1000 + y, p.a + v.k
}
func InterfaceCopies(n int) (int, int) {
	p := pairB{n, 1}
	var x any = p
	p.a = 50
	q := x.(pairB)
	q.b = 7
	r := x.(pairB)
	return p.a + q.a, r.a + r.b
}
func TypedNil(n int) (bool, bool, bool) {
	var p *pairB
	var x any = p
	var g getter
	if n > 3 {
		g = p
	}
	return x == nil, g == nil, x == any((*pairB)(nil))
}
func TypedNilError(n int) (bool, string) {
	f := func() error {
		if n > 3 {
			return errors.New("x")
		}
		return nil
	}
	if err := f(); err != nil {
		return true, err.Error()
	}
	return false, ""
}
func AnyEqual(n int) (bool, bool, bool, bool) {
	var a, b any = n, 3
	var c any = int64(3)
	p, q := &pairB{1, 2}, &pairB{1, 2}
	return a == b, b == c, any(p) == any(q), any(*p) == any(*q)
}
func ArrayOfStructs(n int) (int, int) {
	s := &stateB{}
	s.arrs[0].a = n
	t := s.arrs
	q := &s.arrs[1]
	q.b = 4
	s.arrs[0].a++
	return s.arrs[0].a + s.arrs[1].b, t[0].a + t[1].b
}
func ArrayLoop(n int) (int, int) {
	a := [3]int{n, 1, 2}
	sum := 0
	for i, x := range a {
		a[2] += 5
		sum += x * (i + 1)
	}
	for i := range a {
		a[i]--
	}
	return sum, a[0] + a[2]
}
func SliceLoop(xs []int) (int, int) {
	s := append([]int{1, 2}, xs...)
	sum := 0
	for i, x := range s {
		if i+1 < len(s) {
			s[i+1] += x
		}
		s = append(s, x)
		sum += x
	}
	return sum, len(s)
}
func MapLoop(m map[string]int) (int, int) {
	n := 0
	c := map[string]int{}
	for k, v := range m {
		delete(m, k)
		c[k+"x"] = v
		n++
	}
	return n, len(m) + len(c)
}
func TextLoop(s string) (int, int) {
	n, last := 0, 0
	for i, r := range s + "é" {
		if r > 127 {
			n++
		}
		last = i
	}
	return n, last
}
func IntLoop(n int) (sum int, last int) {
	var i int8
	for i = range int8(n & 15) {
		if i == 9 {
			break
		}
		sum += int(i)
	}
	return sum, int(i)
}
func RangeAssign(xs []int) (int, int) {
	s := &pairB{a: -1, b: -1}
	for i, x := range xs {
		s.a, s.b = i, x
	}
	var i, x int
	for i, x = range xs {
		if x == 2 {
			break
		}
		x = 100
	}
	return s.a*100 + s.b, i*1000 + x
}
func ListLabels(n int) (int, int) {
	a, b, c := &pairB{a: 1}, &pairB{a: 2}, &pairB{a: 3}
	k := 0
outer:
	for i, p := range []*pairB{a, b, c} {
		for _, q := range []*pairB{c, b} {
			k++
			switch {
			case p.a == n:
				continue outer
			case q.a+i == n:
				break outer
			case p == q:
				break
			default:
				q.b += k
			}
			p.b++
		}
	}
	return a.b*100 + b.b*10 + c.b, k
}
func SwitchOrder(n int) (int, int) {
	s := &pairB{}
	f := func(k int) int { s.a = s.a*10 + k; return k }
	switch f(n & 7) {
	case f(1), f(2):
		s.b = 1
	default:
		s.b = 2
	case f(3):
		s.b = 3
	}
	return s.a, s.b
}
func SwitchInit(n int) (r string) {
	switch x := any(n > 3); y := x.(type) {
	case int:
		r = "int"
	case bool:
		r = fmt.Sprint(y)
	}
	switch n := n * 2; {
	case n > 6:
		return r + "big"
	}
	return r
}
func TypeCases(n int, s string) string {
	var x any
	switch {
	case n < 0:
		x = -1
	case n < 3:
		x = s
	case n < 5:
		x = pairB{n, 1}
	case n < 7:
		x = &pairB{n, 1}
	}
	switch y := x.(type) {
	case string, int:
		return fmt.Sprint(y)
	case getter:
		return "getter" + fmt.Sprint(y.get())
	case interface{ sum() int }:
		return "sum" + fmt.Sprint(y.sum())
	case nil:
		return "nil"
	}
	return "none"
}
func CondOrder(n int) (int, int) {
	s := &pairB{a: n & 3}
	k := 0
	for s.get() < 60 && k < 9 {
		k++
		if k == 3 {
			continue
		}
		if s.a > 4 && s.get()%2 == 1 {
			s.b++
		}
	}
	return s.a, k*10 + s.b
}
func PostOrder(n int) (int, int) {
	s := &pairB{}
	step := func() { s.a += 2; s.b += s.a }
	for i := 0; i < n&7; step() {
		i++
		if i == 3 {
			continue
		}
		if s.b > 30 {
			break
		}
		s.b--
	}
	return s.a, s.b
}
func DeferNamed(n int) (p pairB, err error) {
	defer func() {
		p.b = p.a
		if n > 3 {
			err = errors.New("late")
		}
	}()
	defer func(q pairB) { p.a += q.a }(p)
	p.a = 5
	if n == 2 {
		return pairB{n, 9}, errors.New("early")
	}
	return p, nil
}
func DeferNamedOuter(n int) (int, string) {
	p, err := DeferNamed(n)
	if err != nil {
		return p.a*10 + p.b, err.Error()
	}
	return p.a*10 + p.b, ""
}
func DeferLoop(xs []int) (n int) {
	s := &pairB{}
	defer func() {
		for _, x := range xs {
			if x < 0 {
				return
			}
			n += x * s.a
		}
	}()
	defer s.get()
	return s.get()
}
func DeferValue(n int) (out int) {
	p := pairB{n, 1}
	defer func(f func() int) { out = out*100 + f() }(p.sum)
	p.a = 77
	return p.sum()
}
func DeferList(n int) (out int) {
	for _, k := range []*pairB{{1, n}, {2, n}} {
		defer func() { out = out*10 + k.a }()
		if n == 3 {
			break
		}
	}
	return 0
}
func ResultPointer(n int) (int, int) {
	f := func() (r int, p *int) { r = n; p = &r; return r + 1, p }
	x, p := f()
	*p += 5
	return x, *p
}
func OnceLocks(n int) int {
	s := &stateB{}
	set := func() { s.n += 5 }
	if n > 3 {
		s.once.Do(set)
	}
	s.mu.RLock()
	x := s.n
	s.mu.RUnlock()
	s.mu.Lock()
	defer s.mu.Unlock()
	s.once.Do(set)
	s.once.Do(func() { s.n = 100 })
	return x*10 + s.n
}
func ContextKeys(n int) (string, bool) {
	ctx := context.WithValue(context.Background(), keyB("a"), n)
	ctx = context.WithValue(ctx, other("a"), "o")
	ctx = context.WithValue(ctx, "a", nil)
	in := context.WithValue(ctx, keyB("a"), n+1)
	return fmt.Sprint(ctx.Value(keyB("a")), ctx.Value(other("a")), ctx.Value("a"), in.Value(keyB("a")), in.Value(keyB("b")), in.Value(1), in.Value(nil)), in.Err() == nil
}
func ContextPick(n int) (int, bool) {
	s := &pairB{a: n}
	ctx := context.Background()
	if n > 3 {
		ctx = context.WithValue(ctx, keyB("p"), s)
	}
	p, ok := ctx.Value(keyB("p")).(*pairB)
	if ok {
		p.a++
	}
	return s.a, ok
}
func CopyOverlap(xs []int) (int, int) {
	s := append([]int{1, 2, 3}, xs...)
	k := copy(s[1:], s)
	return k, s[len(s)-1]*10 + s[1]
}
func Spread(xs []int) (int, int) {
	f := func(ys ...int) int {
		if len(ys) > 0 {
			ys[0] = 42
		}
		return len(ys)
	}
	n := f(xs...)
	k := 5
	f(k, k)
	if len(xs) > 0 {
		return xs[0], n
	}
	return k, n
}
func Tuple(n int) (int, int) {
	two := func() (int, int) { n++; return n, n * 2 }
	add := func(a int, b int) int { return a*100 + b }
	x := add(two())
	a, b := two()
	a, b = b, a
	return x, a*10 + b
}
func SmallInts(a int8, b uint8, n int) (int8, uint8, uint16, string) {
	s := struct {
		a int8
		b uint8
	}{a, b}
	s.a = -s.a - 1
	s.b = ^s.b + 200
	c := uint16(s.a)
	d := string(rune(n & 0x3ff))
	return s.a >> 1, s.b << 3, c, d
}
func Shifts(n int, u uint) (int, int64, uint8) {
	k := u % 70
	one := 1
	return one << k, int64(-8) >> k, uint8(1<<(n&7)) + 1
}
func ShiftPanic(n int) int {
	s := &pairB{a: n}
	_ = 1 << s.a
	return s.a
}
func Folded(n int) (int, float64, bool, string) {
	const big = 1 << 40 // too large for an int on 386
	x := big >> 20 / 3
	y := 7.0 / 2
	z := 'a' + 1
	return x + n, y, 0.1+0.2 == 0.3, string(z)
}
func FloatVar(f float64) (float64, bool, int) {
	s := &struct{ f, g float64 }{f, 0}
	s.g = s.f * 0
	s.f /= s.g
	return s.g, s.f != s.f, int(f*0) + 1
}
func Texts(s string) (string, int, bool) {
	b := []byte(s)
	t := string(b)
	if len(b) > 0 {
		b[0] = 'z'
	}
	u := string(b)
	c := &stateB{}
	c.b.WriteString(t)
	c.b.WriteString("-")
	return c.b.String() + u, c.b.Len(), t < u
}
func SortTwice(xs []int) ([]int, []int) {
	s := &struct{ desc bool }{}
	less := func(a, b int) int {
		if s.desc {
			return cmp.Compare(b, a)
		}
		return cmp.Compare(a, b)
	}
	a := slices.Clone(xs)
	slices.SortFunc(a, less)
	s.desc = true
	b := slices.Clone(xs)
	slices.SortFunc(b, less)
	return a, b
}
func FindWith(xs []int, k int) (int, bool) {
	p := &pairB{a: k}
	i := slices.IndexFunc(xs, func(x int) bool {
		for j := range 3 {
			if x == p.a+j {
				return true
			}
			if x < 0 {
				break
			}
		}
		return x > 100
	})
	p.a = 5
	return i, slices.ContainsFunc(xs, func(x int) bool { return x == p.a })
}
func Memo(n int) (int, int) {
	calls := 0
	m := map[int]int{}
	f := func(k int) int {
		if v, ok := m[k]; ok {
			return v
		}
		calls++
		v := k * k
		m[k] = v
		return v
	}
	x := f(n) + f(n)
	y := f(3)
	return x + y, calls
}
func MapOfStructs(n int) (int, int) {
	m := map[string]pairB{"a": {n, 1}}
	p := m["a"]
	p.a++
	m["b"] = p
	p.b = 100
	q := m["b"].moved(5)
	return m["a"].a + m["b"].b, q.a + m["zz"].a
}
func SliceOfStructs(n int) (int, int) {
	s := []pairB{{n, 1}, {2, 3}}
	p := &s[0]
	for i, x := range s {
		x.a = 99
		s[i].b += x.a
	}
	s = append(s, pairB{})
	p.a = 1000
	s[0].a++
	return s[0].a, p.a + s[1].b
}
func ShadowNames(n int) (int, bool) {
	type any struct{ len int }
	len := func(x any) int { return x.len * 2 }
	true := n > 3
	int := any{n}
	string := len(int)
	return string, true
}
func generic[T comparable](x, y T, f func(T) int) int {
	if x == y {
		return f(x)
	}
	return -f(y)
}
func Generic(n int) int { return generic(n, 3, nil2) }
func nil2(n int) int    { return n + 2 }

func BuiltinMisc(n int, xs []int) (int, int, int) {
	s := append([]int{n}, xs...)
	m := map[int]int{1: n, n: 2}
	x := min(n, 3, len(s)) + max(n, 2)
	clear(m)
	m[4]++
	clear(s)
	return x, len(m), s[0]
}
func MissingMap(m map[string]int, k string) (int, bool, int) {
	s := &struct{ m map[string]int }{m}
	v, ok := s.m[k]
	s.m = nil
	w, _ := s.m[k]
	m[k] += 2
	return v, ok, w + m[k]
}
func NilWrites(n int) int {
	var p *stateB
	x := 0
	defer func() { x++ }()
	if n > 3 {
		p = &stateB{}
	}
	p.arr[n%3] = 4
	return p.arr[0]
}
func Times(n int) (string, bool) {
	t := time.Unix(int64(n&1023), 0).UTC()
	s := &struct{ at time.Time }{t}
	s.at = s.at.Add(time.Hour)
	var z time.Time
	return s.at.Format(time.RFC3339), z.IsZero() && t.Before(s.at)
}
func FuncFields(n int) int {
	s := &stateB{fn: func(x int) int { return x + 1 }}
	t := s.self()
	old := t.fn
	t.fn = func(x int) int { return old(x) * n }
	return s.fn(2)
}
func FuncPick(n int) int {
	f := func(x int) int { return x + 1 }
	if n > 3 {
		f = func(x int) int { return x * n }
	}
	g := f
	if n == 5 {
		g = nil
	}
	return g(f(2))
}
func AnonStructs(n int) (int, bool) {
	a := struct{ a, b int }{n, 1}
	b := pairB(a)
	c := &b
	c.a++
	return b.a + a.a, a == struct{ a, b int }(b.moved(-1))
}
func ArrayValues(n int) (bool, int) {
	a := [2]pairB{{n, 1}, {2, 3}}
	b := a
	b[0].a++
	c := [...]int{3: n, 1}
	return a == b, b[0].a + c[3] + len(c)
}
func ArrayParam(n int) (int, int) {
	f := func(a [3]int) [3]int { a[0]++; return a }
	s := &stateB{}
	s.arr[0] = n
	b := f(s.arr)
	s.arr = f(b)
	p := &s.arr
	p2 := (*p)[1:]
	p2[0] = 8
	return s.arr[0]*10 + s.arr[1], b[0]
}
func BothSides(n int) (bool, int) {
	s := &pairB{a: n & 3}
	up := func(k int) bool { s.a += k; return s.a > 4 }
	x := (up(1) || up(2)) && (up(3) || !up(-9)) || n == 2 && up(100)
	return x, s.a
}
func ManyReturns(n int) (int, int) {
	a, b := &pairB{a: 1}, &pairB{a: 2}
	f := func() (*pairB, bool) {
		for i, p := range []*pairB{a, b} {
			switch {
			case n == i:
				return p, true
			case n == 5:
				p.b++
				continue
			}
			if n == 6 {
				break
			}
			p.b += 2
		}
		return nil, false
	}
	if p, ok := f(); ok {
		p.a = 50
	} else if n > 7 {
		p.a = 60
	}
	return a.a*100 + a.b, b.a*100 + b.b
}
func Errs(n int) string {
	base := errors.New("base")
	f := func(k int) (err error) {
		defer func() {
			if err != nil {
				err = fmt.Errorf("wrap: %w", err)
			}
		}()
		if k > 2 {
			return base
		}
		return nil
	}
	e := f(n)
	if errors.Is(e, base) {
		return e.Error()
	}
	return fmt.Sprint(e == nil, f(9))
}
func ReadsAfter(xs []int) (int, int) {
	s := append([]int{4}, xs...)
	x := s[0]
	l := len(s)
	s[0] = 9
	s = s[:1]
	return x, l
}
func TempNames(n int) (int, int, int) {
	t, ok, each, part, both := n, n+1, n+2, n+3, n > 3
	for t < 9 && both && t > -20 {
		t, ok = ok, t+2
		each, part = part, each+t
		both = each < 40 && part > 0
	}
	return t*100 + ok, each, part
}
func SortCapture(xs []int) (int, int) {
	s := append([]int{3, 1}, xs...)
	n := 0
	for i := range 2 {
		k := i*2 - 1
		sort.Slice(s, func(a, b int) bool { return s[a]*k < s[b]*k })
		n = n*10 + s[0]
	}
	return n, s[len(s)-1]
}
func PointersInLoop(xs []int) (int, int) {
	a := &pairB{}
	for i, x := range xs {
		b := &pairB{x, i}
		if x > 2 {
			b = a
		}
		b.a += 3
		a.b += b.sum()
	}
	return a.a, a.b
}
func LoopSwap(n int) (int, int) {
	p, q := pairB{n, 1}, pairB{2, 3}
	for i := 0; i < 3; i++ {
		p, q = q, p
		p.a += i
		if q.a > 5 {
			q = p.moved(1)
			break
		}
	}
	return p.a*10 + p.b, q.a*10 + q.b
}
func Fuse(n int) int {
	r, w := 0, 0
loop:
	for i := 0; ; i++ {
		switch {
		case i == n&7:
			break loop
		case i%2 == 0:
			r += i
			continue loop
		}
		for {
			w++
			if w%3 == 0 {
				continue loop
			}
			if w > 10 {
				break
			}
		}
		r += 100
	}
	return r*100 + w
}
func PanicMiddle(n int) (out int) {
	s := &stateB{}
	s.n = 3
	if n > 3 {
		s.ptr.a = s.n
	}
	s.ptr = &pairB{n, 2}
	out = s.ptr.get()
	return out / (n - 1)
}
func PanicArg(n int) int {
	m := map[string]any{"a": n}
	if n > 3 {
		delete(m, "a")
	}
	return m["a"].(int)
}
func InterfaceMethodValue(n int) (int, int) {
	var g getter = counter(n)
	f := g.get
	g = &pairB{n, 2}
	h := g.get
	h()
	return f(), h()
}
func StructAnyField(n int) (bool, bool) {
	a, b := stateB{any: n}, stateB{any: 3}
	c := struct{ x any }{a.any}
	d := struct{ x any }{b.any}
	return c == d, a.any == b.any
}

func NoFallthrough(n int) int {
	s := &pairB{}
	switch n {
	case 1:
		s.a++
		fallthrough
	default:
		s.a++
	}
	return s.a
}
func NoSelect(n int) int {
	c := make(chan int, 1)
	select {
	case c <- n:
	default:
	}
	return <-c
}
func NoRangeFunc(n int) (r int) {
	for x := range slices.Values([]int{1, n}) {
		r += x
	}
	return r
}

type keyC string
type skey struct{ x any }
type nodeC struct {
	n    int
	next *nodeC
}
type pairC struct{ a, b int }
type getterC interface{ get() int }

func (p *pairC) bump() int      { p.a++; return p.a }
func (p pairC) sum() int        { return p.a + p.b }
func (p *pairC) get() int       { p.a++; return p.a*10 + p.b }
func (p *pairC) plus(n int) int { return p.a*100 + n }

func MethodOfNil(n int) int {
	m := map[string]getterC{}
	if n > 3 {
		m["a"] = nil
	}
	f := m["a"].get
	_ = f
	return n
}
func StructKey(n int) int {
	m := map[skey]int{{1}: 2}
	if n > 3 {
		return n
	}
	x := m[skey{[]int{1}}]
	_ = x
	return n
}
func StructKeyLit(n int) int {
	var v any = n
	if n > 3 {
		v = []int{n}
	}
	m := map[skey]int{{v}: 2}
	_ = m
	return n
}

func NoLiteralOrder(n int) int {
	s := &pairC{n, 2}
	f := func(p *pairC, k int) int { return p.a*100 + k }
	return f(&pairC{s.a, 1}, s.bump())
}
func NoLiteralField(n int) int {
	s := &pairC{n, 2}
	return (pairC{s.a, 1}).sum()*10 + (pairC{s.a, 1}).a + s.bump()
}
func NoNewOrder(n int) int {
	s := &pairC{n, 2}
	f := func(p *int, k int) int { return *p*100 + k }
	return f(new(s.a), s.bump())
}
func NoMakeOrder(n int) int {
	s := &pairC{n & 7, 2}
	f := func(p []int, k int) int { return len(p)*100 + k }
	return f(make([]int, s.a), s.bump())
}
func NoAddrOrder(n int) int {
	a, b := &pairC{n, 1}, &pairC{7, 1}
	p := a
	mv := func() int { p = b; return 3 }
	f := func(p *int, k int) int { return *p*100 + k }
	return f(&p.a, mv())
}
func NoDerefOrder(n int) int {
	a, b := pairC{n, 1}, pairC{7, 1}
	p := &a
	mv := func() int { p = &b; return 3 }
	f := func(p pairC, k int) int { return p.a*100 + k }
	return f(*p, mv())
}
func NoClosureOrder(n int) int {
	f := func(int) int { return n }
	g := func(int) int { return -n }
	mv := func() int { f = g; return 3 }
	return f(mv())
}
func BoxOrder(n int) int {
	var g getterC = &pairC{n, 1}
	mv := func() int { g = &pairC{100, 1}; return 3 }
	return g.get()*2 + mv() + g.get()
}
func NoBoxPointerOrder(n int) string {
	p := pairC{n, 1}
	mv := func() int { p.a = 77; return 3 }
	return fmt.Sprint(p, mv())
}
func NoReturnOrder(n int) (pairC, int) {
	p := pairC{n, 1}
	mv := func() int { p.a = 77; return 3 }
	return p, mv()
}
func NoVarOrder(n int) int {
	p := pairC{n, 1}
	mv := func() int { p.a = 77; return 3 }
	var x, y = p.a, mv()
	return x*10 + y
}
func NoNextOrder(n int) (int, int) {
	c := &nodeC{n: 1}
	b := &nodeC{n: 2}
	a := &nodeC{n: n, next: b}
	mv := func() int { a.next = c; return 9 }
	a.next.n = mv()
	return b.n, c.n
}
func NoStoreBoth(n int) (int, int) {
	xs := []int{n, 1, 2}
	i := 0
	mv := func() int { i++; return 9 }
	xs[i] = mv()
	return xs[0], xs[1]
}
func NoScanOrder(n int) string {
	xs := []int{n, 1}
	f := func(a [2]int, k int) int { return a[0]*10 + k }
	a := [2]int{n, 1}
	scan := func() int { k, _ := fmt.Sscan("42", &a[0]); return k }
	return fmt.Sprint(xs[0], f(a, scan()))
}
func RuneOrder(n int) string {
	buf := []byte("abcdef")
	s := string(buf[:2])
	k := utf8.EncodeRune(buf[1:], 'é')
	return s + strconv.Itoa(k+n) + string(buf)
}
func WriterBox(n int) (string, int) {
	var b strings.Builder
	write := func(w io.Writer) { fmt.Fprint(w, n) }
	write(&b)
	l := b.Len()
	c := &b
	write(c)
	return c.String(), l
}
func ErrorsAs(n int) (bool, string) {
	_, err := os.Open("/does/not/exist" + strconv.Itoa(n))
	var e *os.PathError
	if n > 3 {
		err = errors.New("x")
	}
	e2, ok := err.(*os.PathError)
	if ok {
		e = e2
	}
	return e != nil, err.Error()
}
func Locks(n int) int {
	var mu sync.RWMutex
	s := &pairC{n, 1}
	func() {
		mu.RLock()
		defer mu.RUnlock()
		s.a++
	}()
	if n > 3 {
		mu.Lock()
		s.b++
		mu.Unlock()
	}
	mu.Lock()
	mu.Unlock()
	return s.sum()
}
func LockLoop(xs []int) int {
	var mu sync.Mutex
	s := &pairC{}
	for _, x := range xs {
		mu.Lock()
		if x < 0 {
			mu.Unlock()
			continue
		}
		s.a += x
		mu.Unlock()
	}
	return s.a
}
func OnceTwoWays(n int) int {
	var o sync.Once
	s := &pairC{}
	if n > 3 {
		o.Do(func() { s.a = 1 })
	} else {
		s.b = 7
	}
	o.Do(func() { s.a = 2 })
	return s.get()
}
func ParentContext(n int) (r int, ok bool) {
	m := map[string]context.Context{"a": context.Background()}
	k := "a"
	if n > 3 {
		k = "b"
	}
	c := context.WithValue(m[k], keyC("x"), n)
	r, ok = c.Value(keyC("x")).(int)
	return
}
func EmptyFuncs(n int) int {
	var fs []func() int
	for _, k := range []int{1} {
		n += k
	}
	fs = append(fs, func() int { return n })
	n++
	return fs[0]()
}
func BreakBox(xs []int) (int, int) {
	var v any
	k := 0
	for i := 0; i < 3; i++ {
		if w, ok := v.(int); ok {
			k = k*10 + w
		}
		for {
			w := len(xs) + i
			v = w * 2
			if w > 0 {
				break
			}
			i++
		}
		if i == 1 {
			v = "x"
		}
	}
	w, _ := v.(int)
	return k, w
}
func BoxInLoop(xs []int) (int, string) {
	var last any
	out := ""
	for i, x := range xs {
		if p, ok := last.(pairC); ok {
			out += fmt.Sprint(p.a, p.b)
		}
		last = pairC{i, x}
	}
	p, _ := last.(pairC)
	return p.a + p.b, out
}
func FirstMatch(xs []int, k int) (int, int) {
	s := &pairC{}
	f := func() any {
		for i, x := range xs {
			s.b++
			if x == k {
				return pairC{i, x}
			}
			if x == 3 {
				return i
			}
		}
		return nil
	}
	switch v := f().(type) {
	case pairC:
		s.a = v.a + v.b
	case int:
		s.a = -v
	}
	return s.a, s.b
}
func ManyLoops(n int) (int, int) {
	t, r := 0, 0
	for i := range 3 {
		for j := range 2 {
			t := i * j
			r += t
		}
		for j := range 2 {
			t := i + j
			for t > 0 {
				t--
				r++
			}
		}
		for {
			t := r
			t++
			r = t
			if t > n%50 || t > 100 {
				break
			}
		}
	}
	for {
		t++
		k := t + 1
		if k > 5 {
			t = k
			break
		}
	}
	return t, r
}
func ConstPaths(n int) (int, string) {
	x, s := 1, "a"
	if n > 3 {
		x, s = 2, "b"
	}
	switch x {
	case 1:
		s += "one"
	case 2:
		s += "two"
	}
	y := 5
	for i := 0; i < 2; i++ {
		if y == 5 {
			s += "five"
		}
		y = 6
	}
	return x * y, s
}
func NilCompare(xs []int, m map[string]int, n int) (bool, bool, bool, bool) {
	s := &struct {
		xs []int
		m  map[string]int
		f  func()
	}{xs, m, nil}
	if n > 3 {
		s.xs = nil
	}
	return s.xs != nil, s.m == nil, s.f != nil, s.m != nil
}

type pairD struct{ a, b int }

func (p pairD) moved(n int) pairD { p.a += n; return p }

func LoopNames(xs []int) int {
	var v any
	for {
		for i := 0; i < 1; i++ {
		}
		for {
			w := xs[0]
			v = w * 2
			break
		}
		break
	}
	sum := xs[1] + xs[1] + xs[1] + xs[1] + xs[1] + xs[1]
	return v.(int)*1000 + sum
}

func rotate(n, m int) bool {
	x := n / 3
	t := x + 1
	x, t = t, x
	x, t = t+m, x
	return t > x
}

func FirstTry(n, m int) (bool, bool) {
	return n > 0 && rotate(n, m), n < 0 || rotate(m, n)
}

func mix(n, m int) int {
	a := n * m
	t := a + 1
	u := t
	t, a = a, t
	t, u = u, t
	t, a = a+5, t
	return t*100 + a*10 + u
}
func Trial(n, m int) (bool, bool, bool) {
	x := n > 0 && mix(n, m) > 50
	y := n < 9 || mix(m, n) > 60
	z := m > 0 && n > 1 && mix(m, m) > mix(n, 2)
	return x, y, z
}
func TrialLoop(xs []int, n int) (r int) {
	first := true
	for _, x := range xs {
		if first && x > 0 {
			r += mix(x, n)
		}
		t := x
		u := r
		t, u = u, t
		if t > u && mix(t&7, u) > 3 {
			r += u
		}
		first = false
	}
	return r
}

func KeptTemp(xs []int) (string, int) {
	var v any
	n := 0
	for i := range 3 {
		if v != nil && i == 2 {
			break
		}
		for _, x := range xs {
			if w, ok := v.(int); ok && w > x {
				n += w
				continue
			}
			v = x
		}
	}
	return fmt.Sprint(v), n
}
func StructLoop(n int) (int, int) {
	p, q := pairD{n, 1}, pairD{}
	for i := range 4 {
		old := p
		p = p.moved(i)
		p.a, p.b = p.b, p.a
		if old.a == p.b {
			q = old
		} else if i > 2 {
			q, old = old, q
			p.b += old.a
		}
	}
	return p.a*100 + p.b, q.a*10 + q.b
}

type pairE struct{ a, b int }
type getterE interface{ get() int }
type cell[T any] struct {
	v    T
	next *cell[T]
	list []T
}
type numeric interface{ ~int | ~float64 }
type vec[T numeric] struct{ x, y T }

func (c *cell[T]) set(v T) *cell[T] { c.v = v; c.list = append(c.list, v); return c }
func (c *cell[T]) kind() string {
	switch v := any(c.v).(type) {
	case int:
		return "int" + fmt.Sprint(v)
	case string:
		return "string" + v
	}
	var z T
	return fmt.Sprint(z)
}
func (v vec[T]) sum() T       { return v.x + v.y }
func (v vec[T]) half() T      { return (v.x + v.y) / 2 }
func (v *vec[T]) kinds() bool { x := any(v.x + v.y); _, ok := x.(int); return ok }
func make2[T any](v T) *cell[T] {
	return &cell[T]{v: v}
}
func apply[T, U any](x T, f func(T) U) U { return f(x) }

func (p *pairE) get() int { p.a++; return p.a*10 + p.b }

func GenericMake(n int) int {
	c := make2(n)
	c.v++
	return c.v
}

var tableE = map[string]int{"a": 1}
var origin = pairE{1, 2}
var first = &pairE{3, 4}
var grid [3]int

func GlobalPointer2(n int) (int, int) {
	p := first
	first.a = n
	x := p.get()
	return x, first.a - p.a
}
func GlobalArray(n int) (int, int) {
	grid = [3]int{n, 1, 2}
	g := grid
	s := grid[:]
	s[1] = 7
	grid[0]++
	return g[0] + g[1], grid[0] + grid[1]
}
func GlobalOrder(n int) int {
	tableE["a"] = n
	x := tableE["a"]
	set := func() int { tableE["a"] = 5; return 1 }
	y := set()
	return x*10 + y + tableE["a"]
}
func GlobalLoop(xs []int) (int, int) {
	origin = pairE{}
	last := origin
	for _, x := range xs {
		last = origin
		origin.a += x
	}
	return last.a, origin.a
}
func Shaded(n int) (origin int, tableE int) {
	for i := range 3 {
		origin += i * n
		tableE++
	}
	return origin + first2(), tableE
}
func first2() int { return len(tableE) + origin.b*0 }

func Boxes(n int) (string, bool) {
	var x any
	if n > 3 {
		x = n
	} else {
		x = "s"
	}
	y := x
	if n == 6 {
		x = nil
	}
	_, ok := x.(int)
	return fmt.Sprint(x, y), ok
}
func LostInterface(n int) int {
	var g getterE
	switch {
	case n < 0:
		g = &pairE{n, 0}
	case n < 4:
		g = &pairE{1, n}
	}
	if g == nil {
		return -1
	}
	return g.get() + g.get()
}
func ThreeWays(n, m int) (int, int, int) {
	a, b, c := &pairE{a: 1}, &pairE{a: 2}, &pairE{a: 3}
	p := a
	if n > 3 {
		p = b
	} else if m > 3 {
		p = c
		if n == m {
			p.b = 100
		}
	}
	q := p
	switch m {
	case 1, 2:
		q = a
	case 3:
		if n > 1 {
			break
		}
		q = b
		fallthroughs(q)
	}
	p.a += 10
	q.b += 5
	return a.a*100 + a.b, b.a*100 + b.b, c.a*100 + c.b
}
func fallthroughs(p *pairE) { p.a *= 2 }
func NestedSwitch(n, m int) (int, int) {
	a, b := &pairE{a: 1}, &pairE{a: 2}
	f := func() *pairE {
		switch {
		case n > 0:
			switch m {
			case 1:
				return a
			case 2:
				b.b++
			default:
				if n == 3 {
					break
				}
				return b
			}
			a.b++
		case m > 3:
			for i := range 3 {
				b.a += i
			}
			return b
		}
		return &pairE{}
	}
	p := f()
	p.a += 100
	q := f()
	q.b += p.a
	return a.a*1000 + a.b, b.a*1000 + b.b
}
func SwitchInLoop(xs []int) (int, int) {
	a, b := &pairE{}, &pairE{}
	for i, x := range xs {
		p := func() *pairE {
			switch {
			case x < 0:
				return a
			case x == 1:
				a.b++
			case x == 2:
				b.b++
				if i > 1 {
					break
				}
				return b
			}
			if x == 4 {
				return nil
			}
			return b
		}()
		if p == nil {
			continue
		}
		p.a += x + i
	}
	return a.a*100 + a.b, b.a*100 + b.b
}
func TypeSwitchReturn(n int) (int, int) {
	a, b := &pairE{a: 1}, &pairE{a: 2}
	var v any = n
	if n > 3 {
		v = a
	}
	p := func() *pairE {
		switch x := v.(type) {
		case int:
			if x == 1 {
				return b
			}
			b.b++
		case *pairE:
			return x
		}
		a.b++
		return &pairE{}
	}()
	p.a = 70
	return a.a*10 + a.b, b.a*10 + b.b
}
func DeferPick(n int) (out int) {
	a, b := &pairE{a: 1}, &pairE{a: 2}
	if n > 3 {
		defer func() { out += a.a }()
	}
	if n < 6 {
		defer b.get()
		defer func() { out = out*2 + b.b }()
	}
	a.a += n
	b.b = n
	return b.get()
}
func MathMix(n int, f float64) (float64, bool, bool, int) {
	inf := math.Inf(1)
	z := f * 0
	k := math.MaxInt
	k += n
	return inf - f, z == 0, math.NaN() == math.NaN(), k
}
func IntEdges(n int) (int, int8, uint, int) {
	x := math.MinInt
	d := -1
	if n > 3 {
		d = 2
	}
	var s int8 = -128
	s /= int8(d)
	var u uint
	u -= uint(n & 3)
	return x / d, s, u, n % d
}
func Runes(s string) (string, int) {
	var out []rune
	for _, r := range s {
		out = append([]rune{r}, out...)
	}
	t := string(out)
	return strings.ToLower(t), len(t) - len([]byte(s))
}
func Insertion(xs []int) []int {
	s := &struct{ xs []int }{append([]int(nil), xs...)}
	for i := 1; i < len(s.xs); i++ {
		for j := i; j > 0 && s.xs[j-1] > s.xs[j]; j-- {
			s.xs[j-1], s.xs[j] = s.xs[j], s.xs[j-1]
		}
	}
	return s.xs
}
func ArrayOfAny(n int) (bool, any) {
	a := [2]any{n, "x"}
	b := a
	b[0] = 3
	return a == b, a[0]
}
func ArrayOfAnyPanic(n int) bool {
	a := [2]any{n, []int{1}}
	if n > 3 {
		a[1] = nil
	}
	b := a
	eq := a == b
	_ = eq
	return eq
}
func MapOfAnyKeys(n int) (int, bool) {
	m := map[any]int{n: 1, "a": 2}
	m[3] += 5
	_, ok := m[int64(3)]
	return m[n], ok
}
func Fib(n int) int {
	a, b := 0, 1
	for range n & 15 {
		a, b = b, a+b
	}
	return a
}

type pairF struct{ a, b int }
type flagF bool
type level uint8
type holder struct {
	any any
	p   *pairF
	f   flagF
}

func (l level) String() string  { return "L" + strings.Repeat("i", int(l&3)) }
func (h *holder) toggle() flagF { h.f = !h.f; return h.f }

func AnyConstants(n int) (bool, bool, bool, string) {
	var x any = n
	s := &holder{any: 1.5}
	out := ""
	switch x {
	case 3:
		out = "three"
	case 3.0, "a", 'c':
		out = "other"
	case nil:
		out = "nil"
	}
	return x == 3, x == 3.0, s.any == 1.5, out
}
func AnyLists(n int) string {
	xs := []any{1, "a", 'c', 2.5, nil, int8(4), 1 << (n & 3)}
	xs = append(xs, 7, n)
	m := map[any]any{1: 'c', 'c': 1}
	return fmt.Sprintf("%T %v %T", xs, xs, m[1])
}
func Flags(n int, c bool) (bool, bool, bool, string) {
	h := &holder{f: flagF(c)}
	a := h.f && n > 3
	b := h.toggle() || a
	var x any = !b
	var y any = h.f == flagF(n > 2)
	_, ok := x.(flagF)
	_, ok2 := y.(bool)
	return bool(a), ok, ok2, fmt.Sprintf("%T", x)
}
func Levels(n int) (string, level, bool) {
	l := level(n)
	l += 250
	var x fmt.Stringer = l
	l++
	y, ok := x.(level)
	return x.String() + fmt.Sprint(l), y, ok && y+1 == l
}
func ErrorCompare(n int) (bool, bool, int) {
	var err error
	if n > 3 {
		err = io.EOF
	}
	if n == 5 {
		err = errors.New("EOF")
	}
	e := err
	k := 0
	if e == io.EOF || e == io.ErrUnexpectedEOF {
		k++
	}
	return e == io.EOF, e != nil, k
}
func Atomics(n int) int {
	var c atomic.Int64
	d := &c
	c.Add(int64(n))
	d.Add(2)
	return int(c.Load())
}
func BuffersF(n int) (string, string) {
	var a strings.Builder
	parts := []*strings.Builder{&a, {}}
	for i, p := range parts {
		fmt.Fprint(p, i+n)
	}
	a.WriteString("!")
	return a.String(), parts[1].String()
}
func NestedLiterals(n int) int {
	x := n
	f := func() func() int {
		x++
		y := x
		return func() int { x += y; y++; return x*10 + y }
	}
	g := f()
	h := f()
	a := g()
	b := h()
	return a*100 + b + g()
}
func Variables(n int) (int, int) {
	var a, b = n, "x"
	var c, d int
	c, d = d, a
	var e any = c
	{
		var a = d + 1
		c, a = a, len(b)
		d += a
	}
	_, ok := e.(int)
	if ok {
		a++
	}
	return a + c, d
}
func Reuse(n int) (x int, err error) {
	f := func(k int) (int, error) {
		if k > 4 {
			return k, errors.New("big")
		}
		return k * 2, nil
	}
	x, err = f(n)
	if err != nil {
		x, err := f(1)
		if err == nil {
			return x, nil
		}
	}
	y, err := f(n + 1)
	if y, err := f(2); err == nil {
		x += y
	}
	return x + y, err
}
func Swapping(xs []int, n int) []int {
	s := &struct {
		xs   []int
		i, j int
	}{append([]int{n, 5}, xs...), 0, 1}
	s.xs[s.i], s.xs[s.j] = s.xs[s.j], s.xs[s.i]
	s.i, s.j = s.j, len(s.xs)-1
	s.xs[s.i], s.xs[s.j] = s.xs[s.j], s.xs[s.i]
	return s.xs
}
func Matrix(n int) (int, int) {
	var m [2][2]int
	for i := range m {
		for j := range m[i] {
			m[i][j] = i*n + j
		}
	}
	r := m[1]
	m[1][0] = 50
	q := &m[0]
	q[1] = 9
	return r[0] + r[1], m[0][1] + m[1][0]
}
func StopAt(xs []int) (r int) {
	defer func() { r *= 2 }()
	it := &pairF{}
	next := func() (int, bool) {
		if it.a >= len(xs) {
			return 0, false
		}
		it.a++
		return xs[it.a-1], true
	}
	for x, ok := next(); ok; x, ok = next() {
		if x == 3 {
			return r + 100
		}
		r += x
	}
	return r
}
func Filter(xs []int, n int) ([]int, int) {
	h := &pairF{a: n}
	keep := func(x int) bool { return x > h.a || x == h.b }
	var out []int
	for _, x := range xs {
		if keep(x) {
			out = append(out, x)
			h.b = x - 1
		}
	}
	return out, slices.IndexFunc(out, keep)
}
func ConstantIndex(n int, s string) (byte, byte, int) {
	x := "hello"
	i := 1
	a := [...]string{"p", "qq", s}
	return x[i], x[i+1], len(a[i]) + len(a[2]) + len(x[i:3])
}
func Unsigned(n int, u uint) (uint, uint, bool) {
	k := uint(n)
	k--
	z := uint(0)
	z -= u
	return k, z >> 1, k > z
}
func Remainders(n int) (int, int, int) {
	p := &pairF{-7, 2}
	p.a += n
	return p.a / p.b, p.a % p.b, p.a >> p.b & 0xf
}
func LoopPointerStop(xs []int) (int, int) {
	a := &pairF{}
	for i := range xs {
		p := &pairF{b: i}
		if xs[i] > 2 {
			a.a += p.b
			break
		}
		p, q := a, p
		p.b += q.b + 1
	}
	return a.a, a.b
}
func Empty(n int) (r int) {
	switch {
	}
	switch n {
	default:
	}
	for range 0 {
		r++
	}
	if n > 3 {
	} else {
		r = 2
	}
	return
}

func NoWrongUnlock(n int) int {
	var mu sync.RWMutex
	mu.RLock()
	mu.Unlock()
	return n
}

func NoWaitingOnce(n int) int {
	var once sync.Once
	once.Do(func() { once.Do(func() { n++ }) })
	return n
}
