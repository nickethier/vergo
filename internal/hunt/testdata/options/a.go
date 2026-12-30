// Package options has functional options that write to a struct through a
// pointer, where the options are called more than once, see each other's writes,
// or keep variables of their own.
package options

import "errors"

type order struct{ target, dir int }

type limits struct{ low, high int }

type op struct {
	key    []byte
	end    []byte
	sort   *order
	limits *limits
	prefix bool
	from   bool
	count  int
	next   []byte
}

type option func(*op)

func newOp() *op { return &op{key: []byte(""), count: 1} }

func newOpFor(n int) *op {
	if n > 2 {
		return &op{count: n, key: []byte{byte(n)}}
	}
	return &op{count: -n}
}

func newNil(b bool) *op {
	if b {
		return nil
	}
	return &op{}
}

func (o *op) apply(opts []option) {
	for _, f := range opts {
		f(o)
	}
}

func withSort(t, d int) option {
	return func(o *op) {
		if t == 0 && d == 1 {
			d = 0
		}
		o.sort = &order{t, d}
	}
}

func withCount(n int) option { return func(o *op) { o.count += n } }
func double(o *op)           { o.count *= 2 }
func withKey(k string) option {
	return func(o *op) { o.key = []byte(k) }
}
func withPrefix() option {
	return func(o *op) {
		if len(o.key) == 0 {
			o.key, o.end = []byte{0}, []byte{0}
			return
		}
		o.prefix = true
		o.end = append([]byte{}, o.key...)
		o.end[len(o.end)-1]++
	}
}
func withFrom() option { return func(o *op) { o.from = true; o.count-- } }

func isPrefix(opts []option) bool {
	o := newOp()
	for _, f := range opts {
		f(o)
	}
	return o.prefix
}

func isFrom(opts []option) bool {
	o := newOp()
	o.apply(opts)
	return o.from
}

func get(key string, opts ...option) op {
	if isPrefix(opts) && isFrom(opts) {
		panic("both")
	}
	o := op{key: []byte(key)}
	o.apply(opts)
	return o
}

func set(opts ...option) op {
	o := newOp()
	o.apply(opts)
	return *o
}

func (o op) sorted() (int, int, bool) {
	if o.sort == nil {
		return 0, 0, false
	}
	return o.sort.target, o.sort.dir, true
}

func Sort(k string, t, d int) (int, int, bool) { return set(withKey(k), withSort(t, d)).sorted() }

func SortTwice(t, d, e int) (int, int, bool) {
	return set(withSort(t, d), withSort(d, e)).sorted()
}

func NoSort(k string, n int) (int, int, bool) { return get(k, withCount(n)).sorted() }

func SameTwice(t, d, n int) (int, int, int) {
	s, c := withSort(t, d), withCount(n)
	o := set(c, s, c, double, s)
	return o.sort.target, o.sort.dir, o.count
}

func Prefix(k string, n int) (string, string, bool, int) {
	o := get(k, withPrefix(), withCount(n))
	return string(o.key), string(o.end), o.prefix, o.count
}

func Both(k string, n int) (string, string, bool, int) {
	o := get(k, withCount(n), withPrefix(), withFrom())
	return string(o.key), string(o.end), o.from, o.count
}

func BothKey(k, m string) (string, string, bool, int) {
	o := get(k, withFrom(), withKey(m), withPrefix())
	return string(o.key), string(o.end), o.from, o.count
}

func Order(k, m string) (string, string, string, string) {
	a := get(k, withKey(m), withPrefix())
	b := get(k, withPrefix(), withKey(m))
	return string(a.key), string(a.end), string(b.key), string(b.end)
}

func NilFields(k string) (bool, bool, bool, bool) {
	a := get(k, withFrom())
	b := get(k, withPrefix())
	return a.key == nil, a.end == nil, b.key == nil, b.end == nil
}

func NilKey(k string) (bool, bool) {
	a := newOp()
	b := newOpFor(1)
	return a.key == nil, b.key == nil
}

// What a constructor returns.

func Made(n, m int) (int, string, int) {
	o := newOpFor(n)
	withCount(m)(o)
	double(o)
	return o.count, string(o.key), len(o.end)
}

func MadeTwo(n, m int) (int, int) {
	a, b := newOpFor(n), newOpFor(n)
	withCount(m)(a)
	return a.count, b.count
}

func MadeTwoLines(n, m int) (int, int) {
	a := newOpFor(n)
	b := newOpFor(n)
	withCount(m)(a)
	double(b)
	return a.count, b.count
}

func MadeShared(n, m int) (int, int) {
	a := newOpFor(n)
	b := a
	withCount(m)(a)
	double(b)
	return a.count, b.count
}

func MadeCompared(n int) (bool, bool) {
	a, b := newOpFor(n), newOpFor(n)
	return a == b, a == nil
}

func MadeChanged(n, m int) (int, int) {
	a := newOpFor(n)
	b := newOpFor(m)
	c := a
	a = b
	withCount(m)(a)
	double(c)
	return a.count, c.count
}

func MadeNil(b bool, m int) int {
	a := newNil(b)
	if a == nil {
		return -1
	}
	withCount(m)(a)
	return a.count
}

func MadeNilPanics(b bool, m int) int {
	a := newNil(b)
	withCount(m)(a)
	return a.count
}

func MadeKept(n, m int) int {
	a := newOpFor(n)
	l := []*op{a}
	withCount(m)(a)
	return l[0].count*10 + a.count
}

func MadeInLoop(n, m int) int {
	sum := 0
	for i := range min(max(n, 0), 5) {
		a := newOpFor(i)
		withCount(m)(a)
		sum = sum*3 + a.count
	}
	return sum
}

func MadeByClosure(n, m int) (int, int) {
	a := newOpFor(n)
	add := func() { a.count += m }
	add()
	x := a.count
	add()
	return x, a.count
}

func MadeCopied(n, m int) (int, int) {
	a := newOpFor(n)
	b := *a
	withCount(m)(a)
	return a.count, b.count
}

func MadeSlices(n int, k byte) (string, string) {
	a := newOpFor(n)
	b := *a
	if len(a.key) > 0 {
		a.key[0] = k
	}
	return string(a.key), string(b.key)
}

// The struct that a field leads to is shared.

func withLimits(l *limits) option { return func(o *op) { o.limits = l } }
func raise(n int) option {
	return func(o *op) {
		if o.limits != nil {
			o.limits.high += n
		}
	}
}

func SharedLimits(n, m int) (int, int) {
	l := limits{n, n}
	a := set(withLimits(&l), raise(m))
	return a.limits.high, l.high
}

func SharedLimitsTwice(n, m int) (int, int, int) {
	l := limits{n, n}
	a := set(withLimits(&l))
	b := set(withLimits(&l), raise(m))
	return a.limits.high, b.limits.high, l.high
}

func ReadLimits(n, m int) (int, int, bool) {
	l := &limits{n, m}
	a := set(withLimits(l), withCount(m))
	return a.limits.high, a.count, a.limits.low == n
}

func SortShared(t, d int) (int, int) {
	a := set(withSort(t, d))
	b := a
	b.sort = &order{d, t}
	return a.sort.target, b.sort.target
}

func SortSame(t, d int) bool {
	a := set(withSort(t, d))
	b := a
	return a.sort == b.sort
}

func SortWritten(t, d int) (int, int) {
	a := set(withSort(t, d))
	b := a
	b.sort.target++
	return a.sort.target, b.sort.target
}

// Captured variables that options change.

func withNext() option {
	n := 0
	return func(o *op) {
		n++
		o.count += n
	}
}

func Next(m int) (int, int) {
	f := withNext()
	a := get("", f, withCount(m), f)
	b := get("", f)
	return a.count, b.count
}

func counted(n *int) option { return func(o *op) { *n++; o.count += *n } }

func Counted(k string) (int, int) {
	n := 0
	o := get(k, counted(&n), withPrefix(), counted(&n))
	return n, o.count
}

func Collected(k string, m int) (int, int) {
	n := m
	o := get(k, func(o *op) { n += len(o.key); o.count = n }, withCount(m), func(o *op) { n -= o.count })
	return n, o.count
}

// Conditions with two sides.

func hits(opts []option, n int) bool {
	o := newOp()
	o.apply(opts)
	return o.count > n
}

func If(n, m int) int {
	r := 0
	opts := []option{withCount(n), double}
	if n > 0 && hits(opts, m) {
		r = 1
	}
	if n > m || hits(opts, m) {
		r += 2
	}
	if k := n + m; k > 0 && hits(opts, k) {
		r += 4 * k
	}
	if hits(opts, m) && n > 3 {
		r -= 100
	}
	return r
}

func IfElse(n, m int) int {
	opts := []option{withCount(n), double}
	if n > 0 && hits(opts, m) {
		return 1
	} else if m > 0 && hits(opts, n) {
		return 2
	}
	return 3
}

func IfCounts(n, m int) (int, int) {
	c := 0
	opts := []option{counted(&c), withCount(n)}
	if n > 0 && hits(opts, m) {
		c += 10
	}
	return c, n
}

func IfBreaks(n, m int) int {
	i := 0
	for ; i < 5; i++ {
		opts := []option{withCount(i), double}
		if i > n && hits(opts, m) {
			break
		}
		if i == 1 && hits(opts, n) {
			i++
			continue
		}
	}
	return i
}

// Options with errors.

type failing func(*op) error

var errNegative = errors.New("negative")

func size(n int) failing {
	return func(o *op) error {
		if n < 0 {
			return errNegative
		}
		o.count = n
		return nil
	}
}

func open(opts ...failing) (*op, error) {
	o := newOp()
	for _, f := range opts {
		if err := f(o); err != nil {
			return nil, err
		}
	}
	return o, nil
}

func Open(n, m int) (int, bool) {
	o, err := open(size(n), size(m))
	if err != nil {
		return -1, o == nil
	}
	return o.count, o == nil
}

// Lists that options share.

func withBytes(b []byte) option { return func(o *op) { o.key = b } }
func first(c byte) option {
	return func(o *op) {
		if len(o.key) > 0 {
			o.key[0] = c
		}
	}
}

func Lists(k string, c byte) (string, string) {
	b := []byte(k)
	o := set(withBytes(b), first(c))
	return string(b), string(o.key)
}

func ListsLent(b []byte, c byte) string {
	o := set(withBytes(b), first(c))
	return string(o.key)
}

func Appended(k string, c byte) (string, string) {
	b := []byte(k)[:len(k)/2]
	o := set(withBytes(b), func(o *op) { o.next = append(o.key, c) }, func(o *op) { o.end = append(o.key, c+1) })
	return string(o.next), string(o.end)
}

// A constructor that can return nil.

type answer struct {
	parts []*part
	count int
}

type part struct {
	name string
	text []byte
}

func start(from *answer) *answer {
	if from == nil {
		return nil
	}
	return &answer{count: from.count}
}

func short(p *part, only bool) *part {
	if p == nil {
		return nil
	}
	q := &part{name: p.name}
	if !only {
		q.text = p.text
	}
	return q
}

func (a *answer) shorten(only, empty bool) *answer {
	out := start(a)
	if empty {
		out.parts = nil
	} else {
		out.parts = []*part{short(a.parts[0], only)}
	}
	return out
}

func Shorten(name string, n int, only, empty bool) (string, int, int, bool) {
	a := &answer{count: n, parts: []*part{{name: name, text: []byte(name)}}}
	b := a.shorten(only, empty)
	if len(b.parts) == 0 {
		return "", b.count, 0, true
	}
	return b.parts[0].name, b.count, len(b.parts[0].text), b.parts[0].text == nil
}

func ShortenNil(n int, none, empty bool) (int, int) {
	var a *answer
	if !none {
		a = &answer{count: n}
	}
	b := a.shorten(true, empty)
	return b.count, len(b.parts)
}

func StartNil(none bool, n int) int {
	var from *answer
	if !none {
		from = &answer{count: n}
	}
	a := start(from)
	if a == nil {
		return -1
	}
	a.count++
	return a.count
}

func StartLater(none bool, n int) int {
	var from *answer
	if !none {
		from = &answer{count: n}
	}
	a := start(from)
	if n > 3 {
		return n
	}
	a.count++
	return a.count
}

func StartEither(none bool, n int) int {
	var from *answer
	if !none {
		from = &answer{count: n}
	}
	a := start(from)
	if n > 3 && a.count > 5 {
		return n
	}
	if none {
		return -2
	}
	a.count++
	return a.count
}

func StartNow(none bool, n int) int {
	var from *answer
	if !none {
		from = &answer{count: n}
	}
	a := start(from)
	a.count++
	return a.count
}

func StartRecovers(none bool, n int) (out int) {
	var from *answer
	if !none {
		from = &answer{count: n}
	}
	defer func() {
		if recover() != nil {
			out -= 100
		}
	}()
	a := start(from)
	out, a.count = n, 5
	return a.count
}
