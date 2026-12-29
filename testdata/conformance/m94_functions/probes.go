// Package functions passes functions on as values.
package functions

import (
	"bytes"
	"errors"
	"slices"
	"sort"
	"strings"
)

type config struct {
	region string
	limit  int
}

// Option changes one setting.
type Option func(*config)

func WithRegion(r string) Option { return func(c *config) { c.region = r } }

// WithLimit does some work of its own before it returns the option.
func WithLimit(n int) Option {
	if n < 0 {
		n = 0
	}
	return func(c *config) { c.limit = n }
}

// Local is an option made of another one.
func Local() Option { return WithRegion("local") }

func settings(opts ...Option) config {
	c := config{region: "home", limit: 10}
	for _, o := range opts {
		if o == nil {
			continue
		}
		o(&c)
	}
	return c
}

// Host uses functional options.
func Host(name, region string) string { return name + "." + settings(WithRegion(region)).region }

// Plain passes no option.
func Plain(name string) string { return name + "." + settings().region }

// Last gives the same setting twice, with a nil option between them.
func Last(a, b string) string { return settings(WithRegion(a), nil, WithRegion(b)).region }

// Limit uses an option that changes its argument first.
func Limit(n int) (int, string) {
	c := settings(WithLimit(n), Local())
	return c.limit, c.region
}

// Listed collects its options in a slice.
func Listed(region string, n int) (string, int) {
	opts := []Option{WithRegion(region)}
	opts = append(opts, WithLimit(n))
	c := settings(opts...)
	return c.region, c.limit
}

func decode(next func() (byte, error)) (byte, error) { return next() }

// First passes a method of a reader on.
func First(data []byte) (byte, error) {
	r := bytes.NewReader(data)
	return decode(r.ReadByte)
}

type check func(string) error

func atMost(n int) check {
	return func(s string) error {
		if len(s) > n {
			return errors.New("too long")
		}
		return nil
	}
}

func notEmpty(s string) error {
	if s == "" {
		return errors.New("empty")
	}
	return nil
}

func validate(s string, checks ...check) error {
	for _, c := range checks {
		if err := c(s); err != nil {
			return err
		}
	}
	return nil
}

// Valid runs a list of checks until one fails.
func Valid(s string, n int) error { return validate(s, notEmpty, atMost(n)) }

// Has passes a literal that uses id to a generic function.
func Has(ids []int, id int) bool {
	return slices.ContainsFunc(ids, func(x int) bool { return x == id })
}

func filter(xs []int, keep func(int) bool) []int {
	var out []int
	for _, x := range xs {
		if keep(x) {
			out = append(out, x)
		}
	}
	return out
}

// Above keeps the numbers above a limit.
func Above(xs []int, limit int) []int {
	return filter(xs, func(x int) bool { return x > limit })
}

// Find searches a sorted slice.
func Find(xs []int, x int) int {
	return sort.Search(len(xs), func(i int) bool { return xs[i] >= x })
}

type count int

func (c count) even() bool            { return c%2 == 0 }
func (c count) distance(to count) int { return int(to - c) }

// Even passes methods as functions that take the receiver first.
func Even(xs []int, x int) int {
	counts := []count{count(x)}
	for _, x := range xs {
		counts = append(counts, count(x))
	}
	place, _ := slices.BinarySearchFunc(counts, 0, count.distance)
	return 10*place + slices.IndexFunc(counts, count.even)
}

// Trimmed calls a literal from the standard library.
func Trimmed(s string, c byte) string {
	return strings.TrimFunc(s, func(r rune) bool { return r == rune(c) })
}

type counter struct{ n int }

func (c *counter) next() int     { c.n++; return c.n }
func (c counter) plus(x int) int { return c.n + x }

func offset(a int) func(int) int { return func(x int) int { return a*10 + x } }

func combine(a int, f func(int) int, b int) int { return a*10000 + f(b)*10 }

// Order calls next three times, once for the argument of a function that makes
// a function.
func Order(n int) int {
	c := counter{n: n}
	return combine(c.next(), offset(c.next()), c.next())
}

func apply(f func(int) int, x int) int { return f(x) }

// Copied makes a method value that keeps a copy of its receiver.
func Copied(n, x int) int {
	c := counter{n: n}
	add := c.plus
	c.n = 7
	return add(x)*100 + c.n
}

// Shared makes a method value that keeps the address of its receiver.
func Shared(n int) int {
	c := counter{n: n}
	call := func(f func() int) int { return f()*10 + f() }
	sum := call(c.next)
	return sum*10 + c.n
}

// Late changes a variable after it made a literal that reads it.
func Late(n int) int {
	x := n
	c := config{limit: n}
	f := func(y int) int { return c.limit*100 + y }
	c.limit = x + 1
	return apply(f, x)
}

func twice(f func(int) int) func(int) int {
	return func(x int) int { return f(f(x)) }
}

// Twice wraps one function in another.
func Twice(a, x int) int { return twice(func(y int) int { return y*2 + a })(x) }

func orDouble(f func(int) int, x int) int {
	if f == nil {
		f = func(y int) int { return 2 * y }
	}
	return f(x)
}

// Default passes nil for a function, and then a literal.
func Default(x int) (int, int) {
	return orDouble(nil, x), orDouble(func(y int) int { return y + 5 }, x)
}

func weighted(x int, fs ...func(int) int) int {
	total := 0
	for i := range fs {
		if i == 1 && x < 0 {
			break
		}
		total += fs[i](x) - fs[0](i)
	}
	return total + len(fs)
}

// Weighted loops over functions by index, and can stop early.
func Weighted(a, x int) int {
	double := func(y int) int { return 2 * y }
	return weighted(x, double, func(y int) int { return y - a })
}

// Pick passes a literal that can panic.
func Pick(xs []int, i int) int {
	return apply(func(j int) int { return xs[j] }, i)
}

func convert[T, U any](xs []T, f func(T) U) []U {
	out := make([]U, 0, len(xs))
	for _, x := range xs {
		out = append(out, f(x))
	}
	return out
}

// Shifted converts a slice with a generic function and two element types.
func Shifted(xs []int, by int) []int {
	small := convert(xs, func(x int) int16 { return int16(x) })
	return convert(small, func(x int16) int { return int(x) + by })
}

// Filled calls a literal that changes a struct around it.
func Filled(region string, n int) (string, int) {
	c := &config{limit: n}
	set := func(more int) { c.region += region; c.limit += more }
	set(1)
	set(2)
	return c.region, c.limit
}

// Rebound changes a number after it made a literal that reads it.
func Rebound(n int) int {
	f := func() int { return n }
	n++
	return f()*10 + f()
}

func each(xs []int, f func(int)) {
	for _, x := range xs {
		f(x)
	}
}

// Sum passes a literal that changes a number around it.
func Sum(xs []int) int {
	total := 0
	each(xs, func(x int) { total += x })
	return total
}

// Collected passes a literal that appends to a slice around it.
func Collected(xs []int, limit int) []int {
	var out []int
	each(xs, func(x int) {
		if x > limit {
			out = append(out, x)
		}
	})
	return out
}

// Highest declares two variables at once and changes both.
func Highest(xs []int) (int, bool) {
	best, found := 0, false
	each(xs, func(x int) {
		if !found || x > best {
			best, found = x, true
		}
	})
	return best, found
}

// Counted changes a parameter, in a literal and outside it.
func Counted(n int) int {
	next := func() int { n++; return n }
	a := next()
	n += 5
	b := next()
	return a*100 + b
}

// Sentence builds a text in a literal.
func Sentence(a, b string) string {
	s := ""
	add := func(word string) {
		if s != "" {
			s += " "
		}
		s += word
	}
	add(a)
	add(b)
	return s
}

// Nested changes a number from a literal in a literal.
func Nested(xs []int) int {
	total := 0
	scaled := func(k int) { each(xs, func(x int) { total += x * k }) }
	scaled(2)
	scaled(3)
	return total
}

// Passes has a new variable in each pass of its loop.
func Passes(xs []int) int {
	total := 0
	for _, x := range xs {
		var seen int
		y := x
		step := func() { seen++; y += seen }
		step()
		step()
		total += y
	}
	return total
}

// Stepped ends a loop early and changes a number on the way.
func Stepped(xs []int, n int) int {
	steps := 0
	at := slices.IndexFunc(xs, func(x int) bool { steps++; n ^= 1; return x == n })
	return at<<8 | steps
}

// Hidden has two variables with the same name.
func Hidden(ok bool, n int) int {
	k := n
	add := func(x int) { k += x }
	if ok {
		k := 3
		twice := func() { k *= 2 }
		twice()
		add(k)
	}
	return k
}

func halved(n int) (int, bool) { return n / 2, n > 10 }

// Again sets a variable beside a new one.
func Again(n int) int {
	var (
		first     = n
		last, big = halved(first)
	)
	set := func(x int) { first, last = 3, x }
	if big {
		set(first)
	}
	last, large := halved(last)
	if large {
		set(first)
	}
	return last
}

// Wrapped changes a variable after it made a function around a literal that
// reads it.
func Wrapped(n, x int) int {
	f := twice(func(y int) int { return y + n })
	n = x
	return f(1)
}

// Clamped changes a variable before it makes such a function.
func Clamped(n, x int) int { return clamped(n)(x) }

func clamped(n int) func(int) int {
	n = max(n, 0)
	return twice(func(y int) int { return y + n })
}

// Discarded makes functions and does not use them. Go still evaluates what they
// keep, which can panic.
func Discarded(xs []int, i int) int {
	c := counter{n: i}
	_ = offset(c.next())
	_ = []func(int) int{offset(xs[i]), nil}
	return c.n
}

func searched(x int, fs ...func(int) int) int {
	total := len(fs) + 1
	for _, f := range fs {
	search:
		for i := range 2 {
			for j := range 2 {
				if f(i+j) == x {
					break search
				}
				total += i
			}
		}
	}
	if !(len(fs) > 2) {
		total++
	}
	return total
}

// Searched has a label in a loop over functions.
func Searched(x int) int {
	return searched(x, offset(0), func(y int) int { return y * 2 })
}

func numbers(from int) func() int {
	return func() int { from++; return from }
}

// Numbers gets a function that counts its calls.
func Numbers(n int) int {
	next := numbers(n)
	return next() + next()*10
}

type job struct {
	run func(int) int
	at  int
}

// Kept puts a function in a struct.
func Kept(x int) int {
	j := job{run: offset(1), at: x}
	return j.run(j.at)
}

// Chosen decides which function to call.
func Chosen(up bool, x int) int {
	f := offset(1)
	if up {
		f = offset(2)
	}
	return f(x)
}

// Absent calls a nil function, which panics.
func Absent(x int) int { return apply(nil, x) }
