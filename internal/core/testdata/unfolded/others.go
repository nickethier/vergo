package unfolded

import (
	"context"
	"log/slog"
	"reflect"
	"strconv"
)

// Loggers of package log/slog.

type quietE struct{ asked *int }

func (q *quietE) Enabled(_ context.Context, l slog.Level) bool {
	*q.asked += int(l) + 5
	return false
}
func (q *quietE) Handle(context.Context, slog.Record) error { *q.asked = -1; return nil }
func (q *quietE) WithAttrs([]slog.Attr) slog.Handler        { return q }
func (q *quietE) WithGroup(string) slog.Handler             { return q }

type serviceE struct {
	log  *slog.Logger
	seen int
	asks int
}

func newServiceE() *serviceE {
	s := &serviceE{}
	s.log = slog.New(&quietE{&s.asks})
	return s
}

func (s *serviceE) add(n int) int {
	s.log.Info("add", "n", n)
	if n < 0 {
		s.log.Error("negative", "n", n)
		return 0
	}
	s.seen += n
	s.log.WithGroup("").With().DebugContext(context.Background(), "seen", "all", s.seen)
	return s.seen
}

func QuietLogger(a, b int) (int, int) {
	s := newServiceE()
	return s.add(a)*100 + s.add(b), s.asks
}

func NilHandler(a int) int {
	var h slog.Handler
	if a > 3 {
		var n int
		h = &quietE{&n}
	}
	if slog.New(h).Enabled(context.Background(), slog.LevelInfo) {
		return 1
	}
	return 2
}

func NilLogger(a int) int {
	var l *slog.Logger
	if a > 3 {
		l.Info("never")
	}
	return a
}

// Generic functions that get values known only here.

type numberE interface {
	~int | ~int8 | ~uint8 | ~uint | ~float64
}

func numberOfE[T numberE](v any, parse func(string) (T, error)) (T, bool) {
	switch x := v.(type) {
	case T:
		return x, true
	case int:
		return T(x), true
	case int8:
		return T(x) + 1, true
	case bool:
		if x {
			return 1, true
		}
		return 0, true
	case nil:
		return 0, false
	case string:
		if n, err := parse(x); err == nil {
			return n, true
		}
	}
	var none T
	return none, false
}

func parseE[T numberE](s string) (T, error) {
	n, err := strconv.Atoi(s)
	if err != nil {
		return 0, err
	}
	return T(n), nil
}

func GenericInt(n int, s string, b bool) (int, int, int, int) {
	x, ok := numberOfE(any(n), parseE[int])
	y, _ := numberOfE(any(b), parseE[int])
	z, _ := numberOfE[int](strconv.Itoa(n), parseE)
	w, other := numberOfE[int](s, parseE[int])
	if ok == other {
		w++
	}
	return x, y, z, w
}

func GenericByte(n int, m int8) (uint8, uint8, bool, uint8) {
	x, _ := numberOfE(any(n), parseE[uint8])
	y, _ := numberOfE(any(m), parseE[uint8])
	z, ok := numberOfE(nil, parseE[uint8])
	return x, y, ok, z
}

func GenericFloat(n int, m int8) (float64, bool, float64) {
	x, _ := numberOfE(any(n), parseE[float64])
	y, ok := numberOfE(any(m), parseE[float64])
	return x, ok, y
}

type coupleE[T any] struct {
	first, second T
	n             int
}

func bothE[T any](a, b T, change func(*coupleE[T])) (out coupleE[T]) {
	p := &coupleE[T]{first: a, second: b}
	list := []T{a, b}
	change(p)
	for _, v := range list {
		out = coupleE[T]{v, p.second, p.n + len(list)}
	}
	return
}

func GenericPairs(a int, s string) (int, int, string, string) {
	p := bothE(a, 2, func(p *coupleE[int]) { p.second, p.n = p.first+p.second, a })
	q := bothE(s, "b", func(p *coupleE[string]) { p.second += p.first })
	return p.first + p.second, p.n + q.n, q.first, q.second
}

func depthE[T any](v T, n int) int {
	if n <= 0 {
		return 0
	}
	return 1 + depthE([]int{n}, 0) + len(any([]T{v}).([]T))
}

func GenericCalls(a int) (int, int) { return depthE(&a, 1), depthE("x", a%2) }

func constantE[T ~int8 | ~uint8](x T) (T, T, bool) {
	const big = 100
	var zero T
	return x + big + big/3, x<<1 ^ 7, zero-x > 0
}

func GenericConstants(a int8, b uint8) (int8, int8, bool, uint8, uint8, bool) {
	x, y, u := constantE(a)
	z, w, v := constantE(b)
	return x, y, u, z, w, v
}

type closerE interface{ close() int }

type doorE struct{ n int }

func (d *doorE) close() int { d.n++; return d.n }

// The method of a type parameter has no such form.
func shutE[T closerE](v T) int { return v.close() + v.close() }

func NoParameterMethod(a int) int { return shutE(&doorE{a}) }

// Package reflect names the type of a value.

type nameE string

func kindE(v any) (string, int) {
	if v == nil {
		return "nil", 0
	}
	t := reflect.TypeOf(v)
	switch t.Kind() {
	case reflect.Ptr:
		return "pointer" + t.Name(), 1
	case reflect.String, reflect.Slice:
		return t.Name(), 2
	}
	if t == reflect.TypeOf(1) {
		return "whole", int(t.Kind())
	}
	return t.Name(), int(t.Kind())
}

func ReflectKinds(a int, s string, b byte, f float64) (out []string, sum int) {
	add := func(v any) {
		name, n := kindE(v)
		out = append(out, name)
		sum = sum*3 + n
	}
	add(a)
	add(s)
	add(b)
	add(f)
	add(nameE(s))
	add(&doorE{a})
	add(doorE{a})
	add(nil)
	add([]int{a})
	add(true)
	add('x')
	add([2]int{})
	add(map[string]int{})
	add(kindE)
	return out, sum + a
}

// Lists of structs.

type stepE struct {
	kind int
	name string
	then []stepE
	stop func(int) bool
}

func (s stepE) writes() bool {
	if s.kind == 2 {
		return true
	}
	for _, t := range s.then {
		if t.writes() {
			return true
		}
	}
	return false
}

func chooseE(b bool, name string) stepE {
	if b {
		return stepE{kind: 2, name: name}
	}
	return stepE{kind: 1, name: name}
}

func ListOfSteps(a, b bool, name string) (bool, bool, string) {
	x := groupE(chooseE(a, name), chooseE(b, "b"))
	y := stepE{then: []stepE{{name: "c"}, x}}
	return x.writes(), y.writes(), y.then[1].then[0].name
}

func groupE(steps ...stepE) stepE { return stepE{then: steps} }

type opE[A, B any] func(A, B) (A, error)

func foldE[A, B any](list []B, start A, op opE[A, B]) (out A, err error) {
	out = start
	for i := range list {
		if out, err := op(out, list[i]); err != nil {
			return out, err
		} else if i > 5 {
			return out, nil
		}
		out, err = op(out, list[i])
	}
	return
}

func sumE[T int8 | int16 | int](a T, b int) (T, error) {
	if b == 7 {
		return a / T(b-7), nil
	}
	return a*3 + T(b), nil
}

func GenericFold(list []int, a int8) (int8, int16, bool) {
	calls := 0
	x, err := foldE[int8, int](list, a, func(x int8, b int) (int8, error) { calls++; return sumE(x, b) })
	y, _ := foldE(list, int16(a), sumE[int16])
	return x + int8(calls), y, err == nil
}

type edgesE struct {
	low, high func(any) (int, bool)
	last      *int
}

func boundE[T int8 | uint8 | string](limit T, use func(T) int, hit *int) func(any) (int, bool) {
	return func(v any) (int, bool) {
		x, ok := v.(T)
		if !ok {
			return -1, false
		}
		defer func() { *hit++ }()
		if x < limit {
			x += x
		}
		return use(x), x == limit
	}
}

func GenericTable(a int8, b uint8, s string) (int, int, int, int, bool) {
	var hits int
	t := &edgesE{last: &hits}
	t.low = boundE(5, func(x int8) int { return int(x) * 2 }, t.last)
	t.high = boundE("m", func(x string) int { return len(x) + hits }, t.last)
	x, _ := t.low(a)
	y, _ := t.high(s)
	z, ok := t.low(b)
	return x, y, z, hits, ok
}

func pointerE[T any](v T) *T { return &v }

func swapE[T any](a, b *T) { *a, *b = *b, *a }

func GenericPointers(a, b int, s string) (int, int, string, bool) {
	p, q, r := pointerE(a), pointerE(b), pointerE(s)
	if a > b {
		swapE(p, q)
	}
	x := pointerE(p)
	**x += 10
	u := pointerE(coupleE[string]{first: *r, n: *q})
	swapE(&u.first, &u.second)
	return *p, *q, u.first + "/" + u.second, *x == p
}

func textE[T ~string | ~[]byte](v T, n int) (string, int) {
	if n >= 0 && n < len(v) {
		c := v[n]
		return string(v[n:]) + string(rune(c)), int(c)
	}
	return string(v), len(v)
}

func GenericText(s nameE, n int) (string, int, string, int) {
	a, b := textE(s, n)
	c, d := textE([]byte(s), n+1)
	return a, b, c, d
}

func zeroE[T comparable](v T) (string, bool) {
	var none T
	switch any(none).(type) {
	case int, int8:
		return "number", v == none
	case nil:
		return "nothing", v == none
	case string:
		return "text", v == none
	case *int, error:
		return "other", v == none
	}
	return "more", v == none
}

func GenericZeros(a int, s string, on bool) (out []string, n int) {
	add := func(name string, zero bool) {
		out = append(out, name)
		if n *= 2; zero {
			n++
		}
	}
	add(zeroE(a))
	add(zeroE(s))
	add(zeroE(on))
	add(zeroE(&a))
	add(zeroE(coupleE[int]{first: a}))
	add(zeroE[*int](nil))
	return out, n
}

func markE[T any](T) any {
	type mark struct{ n int }
	return mark{1}
}

// Each instance of the function has a type of its own.
func NoLocalMarks(a int) (bool, bool) {
	x, y := markE(a), markE("x")
	return x == y, x == markE(a+1)
}

func sameE(a, b *int, change func()) bool {
	x := *a
	change()
	return x == *b
}

func ComparedWithItself(a, b int, s string, f float64) (bool, bool, bool, bool, bool) {
	n := a
	g := func() string { n++; return s }
	return a == a, s+"x" == g()+"x", f == f, sameE(&n, &n, func() { n += b }), int8(a) == int8(a)
}

// Orders of effects around a logger that writes nothing.

type spokenE struct{ n *int }

func (s spokenE) String() string { *s.n += 100; return "spoken" }

func (s spokenE) LogValue() slog.Value { *s.n += 1000; return slog.IntValue(*s.n) }

func countE(n *int) int { *n = *n*2 + 1; return *n }

func LoggedArguments(a int) (int, int, int) {
	n, asks := a%5, 0
	l := slog.New(&quietE{&asks})
	l.Warn("a", "x", countE(&n), "y", spokenE{&n}, "z", n)
	before := n
	l.Info("b", "n", countE(&n), "s", spokenE{&n})
	return before, n, asks
}

func PanicBeforeLog(a int, list []int) (out int) {
	var l *slog.Logger
	n := a
	defer func() { out = n }()
	l.Info("x", "first", countE(&n), "second", list[2])
	return 7
}

func NilLoggerArguments(a int) int {
	n := a
	var l *slog.Logger
	if a > 4 {
		asks := 0
		l = slog.New(&quietE{&asks})
	}
	l.Error("x", "n", countE(&n))
	return n
}

type switchE struct{ on bool }

func (s *switchE) Enabled(_ context.Context, l slog.Level) bool { s.on = !s.on; return false }
func (s *switchE) Handle(context.Context, slog.Record) error    { panic("handled") }
func (s *switchE) WithAttrs(as []slog.Attr) slog.Handler        { return &switchE{len(as) > 1} }
func (s *switchE) WithGroup(name string) slog.Handler           { return &switchE{name == "g"} }

func SwitchedLogger(a bool, name string) (bool, bool) {
	h := &switchE{a}
	l := slog.New(h)
	for range 3 {
		l.Debug("again")
	}
	g := l.WithGroup(name)
	g.Info("once")
	return h.on, g.Handler() == slog.Handler(h)
}

// Numbers whose type is known only here.

func wrapE[T int8 | uint16 | int32 | uint | int](x T, n int) (T, T, bool) {
	return x*T(n) + T(n)<<7, T(uint8(n)) / (x | 1), x+T(n) < x
}

func GenericWraps(a, n int) (int8, int8, uint16, uint, bool, int32, int) {
	b, c, _ := wrapE(int8(a), n)
	d, _, _ := wrapE(uint16(a), n)
	e, _, f := wrapE(uint(a), n)
	g, _, _ := wrapE(int32(a), n)
	h, _, _ := wrapE(a<<20, n)
	return b, c, d, e, f, g, h
}

func roundE[T float32 | float64](x T, n int) (T, bool) {
	third := x / 3
	return third*T(n) + 0.1, third == T(float32(third))
}

func GenericRounds(n int) (float64, bool, float32, bool) {
	a, b := roundE(float64(n), n)
	c, d := roundE(float32(n), n+1)
	return a, b, c, d
}

func orderE[T any](v any, n *int, list []T) (T, int) {
	x, y := v.(T), list[countE(n)]
	_ = y
	return x, *n
}

func GenericPanics(a int, s string) (n int, out string) {
	defer func() { out += "!" }()
	n = a
	x, _ := orderE(any(s), &n, []string{"a", "b", "c", "d", s})
	y, _ := orderE[int](any(s), &n, nil)
	return n + y, x
}

// Lists that the rule writes out share memory with their copies.

func ListsOfStepsShared(a bool, name string) (string, string, int) {
	list := []stepE{chooseE(a, name), {name: "z"}}
	s := groupE(list...)
	t := groupE(list[0], list[1])
	list[0].name = "changed"
	return s.then[0].name, t.then[0].name, len(s.then) + len(t.then)
}

func NoListOfStepsOut(a bool, i int) (string, bool) {
	s := groupE(chooseE(a, "x"), chooseE(!a, "y"))
	u := groupE(s.then...)
	return u.then[i].name, u.then[i].writes()
}
