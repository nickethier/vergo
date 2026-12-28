// Package found has the smallest code for each kind of wrong model that a hunt
// found. Vergo has to refuse a function here or agree with compiled Go.
package found

import (
	"bytes"
	"crypto/subtle"
	"errors"
	"fmt"
	"io"
	"math/bits"
	"strings"
)

type op func(int) int

func wrap(f op) op   { return func(x int) int { return f(x) + 1 } }
func adder(n int) op { return func(x int) int { return x + n } }

func Captured(a, b int) int { f := wrap(func(x int) int { return x + a }); a = b; return f(0) }
func Dropped(xs []int) int  { _ = adder(xs[0]); return 1 }
func Passes(a int) int {
	fs := []op{}
	for range []op{nil, nil} {
		n := a
		a++
		fs = append(fs, func(x int) int { n += x; return n })
	}
	return fs[0](0)
}

type ve struct{ c int }

func (m ve) Error() string { return "ve" }

var V1 error = ve{1}
var V2 error = ve{1}

func SameErrors() bool { return V1 == V2 }

type L struct{ Xs []int }

func (l *L) Set(x int) int { l.Xs[0] = x; return x }
func OtherName() (int, int) { l := L{Xs: []int{1}}; xs := l.Xs; return xs[0], l.Set(5) }

type P struct{ A, B int }

func (p *P) Inc() int           { p.A++; return p.A }
func EarlierPointer(a int) (int, int) { p := P{a, 0}; q := &p.A; return *q, p.Inc() }

func put(b []byte) int     { b[0] = 7; return 1 }
func LentArray() (byte, int) { var a [2]byte; return a[0], put(a[:]) }

func Carry(a, b, c uint64) (uint64, uint64) { return bits.Sub64(a, b, c) }
func Subtle(a, b uint8) int                { return subtle.ConstantTimeByteEq(a, b) }

type M struct{ M map[string]int }

func (m *M) Put(x int) int { m.M["a"] = x; return x }
func OtherMapName(x int) (int, int) { v := M{M: map[string]int{"a": 1}}; m := v.M; return m["a"], v.Put(x) }

func UntypedCount(x uint) int { return 1 << (-7 >> x) }

type counted struct{ n int }

func newCounted(n int) *counted { return &counted{n} }
func (c *counted) next() int    { c.n++; return c.n }
func NewInLoop(xs []int) int {
	s := 0
	for _, x := range xs {
		c := newCounted(x)
		for range 2 {
			s += c.next()
		}
	}
	return s
}
func (c *counted) get() int { return c.n }
func AfterLoop(xs []int) int {
	s := 0
	for _, x := range xs {
		s = (s + x) % 100
	}
	c := newCounted(s)
	for range 2 {
		s += c.next()
	}
	return s
}
func AfterLoopRead(xs []int) int {
	s := 0
	for _, x := range xs {
		s = (s + x) % 100
	}
	c := newCounted(s)
	for range 2 {
		s += c.get()
	}
	return s
}

// A package variable can hide a value of a type that has a copy for the reader.
type inbox struct{ r *bytes.Reader }
type scanner struct{ in io.ByteReader }

var (
	E1       error = ve{3}
	E2             = fmt.Errorf("e2: %w", E1)
	E3             = makeError()
	E4       error = &pe{4}
	Plain          = errors.New("plain")
	Anything any   = ve{5}
	Holder         = struct{ E error }{ve{6}}
	List           = []error{ve{7}, Plain}
	Table          = map[string]error{"a": ve{8}}
	Make           = func() error { return ve{9} }
)

type pe struct{ c int }

func (p *pe) Error() string { return "pe" }
func makeError() error      { return ve{2} }

func start(s string) int {
	in := &inbox{r: bytes.NewReader([]byte(s))}
	b, _ := in.r.ReadByte()
	return int(b)
}
func AssertVariable(s string) (int, int) { n := start(s); e, _ := E1.(ve); return n, e.c }
func MustAssert(s string) int            { n := start(s); _ = E1.(ve); return n }
func AssertLocal(s string) (int, bool) {
	p := &scanner{in: strings.NewReader(s)}
	b, _ := p.in.ReadByte()
	e := E1
	_, ok := e.(ve)
	return int(b), ok
}
func SwitchVariable(s string) (int, int) {
	n := start(s)
	switch e := E1.(type) {
	case ve:
		return n, e.c
	}
	return n, -1
}
func AsVariable(s string) (int, bool, int) { n := start(s); var e ve; ok := errors.As(E1, &e); return n, ok, e.c }
func AsWrapped(s string) (int, bool)       { n := start(s); var e ve; return n, errors.As(E2, &e) }
func AssertMade(s string) (int, bool)      { n := start(s); _, ok := E3.(ve); return n, ok }
func AssertPointer(s string) (int, bool)   { n := start(s); _, ok := E4.(*pe); return n, ok }
func AssertAny(s string) (int, bool)       { n := start(s); _, ok := Anything.(ve); return n, ok }
func AssertField(s string) (int, bool)     { n := start(s); _, ok := Holder.E.(ve); return n, ok }
func AssertElement(s string) (int, bool)   { n := start(s); _, ok := List[0].(ve); return n, ok }
func AssertEntry(s string) (int, bool)     { n := start(s); _, ok := Table["a"].(ve); return n, ok }
func AssertCalled(s string) (int, bool)    { n := start(s); _, ok := Make().(ve); return n, ok }
func CompareNew(s string) (int, bool)      { n := start(s); return n, E1 == error(ve{3}) }
func IsNew(s string) (int, bool)           { n := start(s); return n, errors.Is(E1, ve{3}) }
func PassAssert(s string) (int, bool)      { n := start(s); return n, isVe(E1) }
func isVe(err error) bool                  { _, ok := err.(ve); return ok }
func AssertPlain(s string) (int, bool)     { n := start(s); _, ok := Plain.(ve); return n, ok }
