// Package returned has functions that return lists of functions, or of structs
// with functions.
package returned

import (
	"errors"
	"slices"
)

type op func(int) int
type ops func() []op

func add(n int) op     { return func(x int) int { return x + n } }
func times(n int) op   { return func(x int) int { return x * n } }
func double(x int) int { return x * 2 }
func run(x int, fs ...op) int {
	for _, f := range fs {
		x = f(x)
	}
	return x
}

func list(first op, more ...op) ops { return func() []op { return append([]op{first}, more...) } }
func one(f op) ops                  { return func() []op { return []op{f} } }
func fixed() []op                   { return []op{double, add(3)} }
func pair(a, b int) []op            { return []op{add(a), times(b)} }
func same(fs []op) []op             { return fs }
func some(a, b bool, n int) []op {
	var fs []op
	if a {
		fs = append(fs, add(n))
	}
	n++
	if b {
		n *= 2
		fs = append(fs, times(n))
	}
	return fs
}
func named(a bool, n int) (out []op) {
	out = append(out, add(n))
	if a {
		out = append(out, double)
	}
	return
}
func namedToo(a bool, n int) (out []op) {
	if a {
		out = append(out, double)
	}
	return append(out, add(n))
}

func One(x, y int) int       { return run(x, one(add(y))()...) }
func List(x, y int) int      { return run(x, list(add(y), double, times(3))()...) }
func ListAlone(x, y int) int { return run(x, list(add(y))()...) }
func ListNil(x int) (int, bool) {
	f := list(nil, double)
	n := 0
	for i, g := range f() {
		if g == nil {
			n += i + 10
			continue
		}
		n += g(x)
	}
	return n, f == nil
}
func Fixed(x int) int   { return run(x, fixed()...) }
func Pair(x, y int) int { return run(x, pair(y, x)...) }
func Twice(x, y int) int {
	f := list(add(y), double)
	a := f()
	b := f()
	a = append(a, add(100))
	b = append(b, times(7))
	return run(x, a...)*1000 + run(x, b...)
}
func Range(x, y int) int {
	for i, f := range pair(x, y) {
		x += f(i)
	}
	return x
}
func Labeled(x, y int) int {
outer:
	for _, f := range pair(x, y) {
		for j := range 3 {
			x += f(j)
			if x > 40 {
				continue outer
			}
			if x < -40 {
				break outer
			}
		}
	}
	return x
}
func Some(x int, a, b bool) (int, int, bool) {
	fs := some(a, b, x)
	return run(x, fs...), len(fs), fs == nil
}
func Named(x int, a bool) int    { return run(x, named(a, 4)...) }
func NamedToo(x int, a bool) int { return run(x, namedToo(a, x)...) }
func Both(x, y int, a bool) int {
	fs := append(pair(x, y), some(a, !a, y)...)
	return run(x, fs...)*10 + len(fs)
}
func Same(x, y int) int {
	fs := same(pair(x, y))
	return run(y, fs...)
}
func Nested(x, y int) int   { return run(x, same(same(fixed()))...) }
func Appended(x, y int) int { return run(y, append(append(fixed(), add(y)), pair(x, 2)...)...) }

// The variable changes after the list was made, or after the function was.
func Later(x, y int) int {
	fs := pair(y, 3)
	f := list(add(y), fs...)
	y = 50
	fs = append(fs, add(1000))
	return run(x, f()...) + run(x, fs...)*3 + y
}

// Each call makes its own counter.
func counters() []func() int {
	n := 0
	return []func() int{func() int { n++; return n }, func() int { n += 10; return n }}
}
func Counters(x int) int {
	a := counters()
	b := counters()
	s := 0
	for _, f := range a {
		s = s*10 + f()
	}
	for _, f := range a {
		s = s*10 + f()
	}
	for _, f := range b {
		s = s*10 + f()
	}
	return s + x
}

// The function counts its calls.
func Calls(x int) int {
	n := 0
	f := func() []op { n++; return []op{add(n), times(n + 1)} }
	a := f()
	b := f()
	return run(x, a...)*100 + run(x, b...) + n*10000
}
func InLoop(xs []int, x int) int {
	for i, y := range xs {
		for _, f := range pair(y, i) {
			x = f(x) + 1
		}
	}
	return x
}
func InBranch(x int, a bool) int {
	if a {
		return run(x, pair(x, 2)...)
	} else if run(x, fixed()...) > 20 {
		return -1
	}
	return x
}

type server struct {
	limit int
	seen  int
}

func (s server) above(x int) int { return x + s.limit }
func (s *server) note(x int) int { s.seen += x; return x + s.seen }
func (s *server) checks() []op   { return []op{s.above, s.note, s.note} }
func (s server) fixed() []op     { return []op{s.above, double} }

func Methods(x, y int) int {
	s := &server{limit: y}
	r := run(x, s.checks()...)
	return r*100 + s.seen
}
func MethodCopies(x, y int) int {
	s := server{limit: y}
	fs := s.fixed()
	s.limit = 100
	return run(x, fs...) + s.limit
}

func (s *server) sums() []op {
	fs := []op{double}
	if s.limit > 3 {
		fs = append(fs, func(x int) int { return x + s.limit })
	}
	return fs
}
func (s *server) sum(x int) int {
	for i, f := range s.sums() {
		x = f(x) + i
	}
	return x
}
func (s *server) SumOf(x int) int { return s.sum(x) + s.seen }
func MethodReads(x, y int) int    { s := &server{limit: y}; return s.sum(x) }
func MethodRange(x, y int) int {
	s := server{limit: y}
	for _, f := range s.sums() {
		x = f(x)
	}
	return x
}

type rule struct {
	name  string
	cost  int
	check func(int) error
}

var errSmall, errBig = errors.New("small"), errors.New("big")

func rules(low, high int) []rule {
	return []rule{
		{"low", 1, func(x int) error {
			if x < low {
				return errSmall
			}
			return nil
		}},
		{name: "high", check: func(x int) error {
			if x > high {
				return errBig
			}
			return nil
		}},
		{name: "none", cost: 5},
	}
}
func Rules(x, low, high int) (string, int) {
	cost := 0
	for _, r := range rules(low, high) {
		cost += r.cost
		if r.check == nil {
			continue
		}
		if err := r.check(x); err != nil {
			return r.name, cost
		}
	}
	return "", cost
}

// The caller of an earlier version kept this list for a nil test.
func maybeNil(a bool) []op {
	var fs []op
	if a {
		fs = []op{}
	}
	return append(fs, same(nil)...)
}
func empty() []op     { return nil }
func emptyList() []op { return []op{} }
func Nil(x int) (bool, bool, int) {
	a := empty()
	b := emptyList()
	return a == nil, b == nil, run(x, a...) + len(b)
}

func Clone(x, y int) int {
	fs := pair(x, y)
	gs := slices.Clone(fs)
	fs = append(fs, double)
	gs = append(gs, add(1))
	return run(x, fs...)*100 + run(y, gs...)
}
func keeps(fs ...op) ops {
	kept := slices.Clone(fs)
	return func() []op { return kept }
}
func Keeps(x, y int) int { return run(x, keeps(add(y), double)()...) }
func CloneNil() (bool, bool) {
	a := slices.Clone(empty())
	b := slices.Clone(emptyList())
	return a == nil, b == nil
}

// The arguments run before the function, in order.
func Arguments(x int) int {
	n := x
	next := func() int { n++; return n }
	fs := pair(next(), next())
	return run(1, fs...)*100 + n
}
func builds(x int, a bool) func(int) int {
	fs := append(some(a, true, x), add(1))
	return func(y int) int { return run(y, fs...) }
}
func Builds(x, y int, a bool) int { return builds(x, a)(y) + builds(y, !a)(x) }
func Panics(x int) int {
	div := func(n int) []op { return []op{add(10 / n)} }
	return run(x, div(x)...)
}
func generic[T any](f func(T) T, n int) []func(T) T {
	return []func(T) T{f, func(x T) T { return f(f(x)) }}[:]
}
func genericPair[T any](f, g func(T) T) []func(T) T { return []func(T) T{f, g, f} }
func Generic(x, y int) int {
	for _, f := range genericPair(double, add(y)) {
		x = f(x)
	}
	return x
}

func sorted3(a, b, c int) []int {
	if a > b {
		return []int{b, a, c}
	}
	return []int{a, b, c}
}

// PlaceOf reads the list that a call with three arguments returns.
func PlaceOf(a, b, c, i int) int { return sorted3(a, b, c)[i] }

func PartOf(a, b, c, i int) int { return len(sorted3(a, b, c)[i:]) }
