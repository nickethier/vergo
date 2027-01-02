// Package parsefloat exercises ParseFloat through copies and multiple calls.
package parsefloat

import (
	"errors"
	"math"
	"strconv"
)

type number struct {
	value  float64
	failed bool
}

func parse(s string) number {
	f, err := strconv.ParseFloat(s, 64)
	return number{f, err != nil}
}

func Bits(s string) uint64   { return math.Float64bits(parse(s).value) }
func Failed(s string) bool   { return parse(s).failed }
func Negative(s string) bool { return math.Signbit(parse(s).value) }
func Infinite(s string) bool { return math.IsInf(parse(s).value, 0) }
func Missing(s string) bool  { return math.IsNaN(parse(s).value) }
func Fraction(s string) bool {
	n := parse(s)
	return !n.failed && 0 <= n.value && n.value <= 1
}
func Finite(s string) bool {
	n := parse(s)
	return !n.failed && !math.IsNaN(n.value) && !math.IsInf(n.value, 0)
}
func UseError(s string) int {
	v, err := strconv.ParseFloat(s, 64)
	if err != nil {
		if math.IsInf(v, 0) {
			return 1
		}
		return 2
	}
	return 0
}
func Choose(a, b string) bool {
	n := parse(a)
	if n.failed {
		n = parse(b)
	}
	return n.value < 0
}
func Copy(a, b string) bool {
	n := parse(a)
	m := n
	n = parse(b)
	return m.failed != n.failed
}
func Partial(a, b string) bool {
	n := parse(a)
	m := n
	m.value = parse(b).value
	return m.failed || n.value < m.value
}
func Capture(a, b string) bool {
	n := parse(a)
	read := func() bool { return n.failed }
	n = parse(b)
	return read()
}
func Change(a, b string) bool {
	n := parse(a)
	store := func() { n = parse(b) }
	store()
	return n.failed
}
func Through(s string) bool {
	f := func(t string) float64 { return parse(t).value }
	return f(s) > 0
}
func Two(s string) bool { return parse(s).value == parse(s).value }
func Reassign(a, b string) bool {
	v, err := strconv.ParseFloat(a, 64)
	if err == nil {
		v, err = strconv.ParseFloat(b, 64)
	}
	return err == nil && v < 0
}
func (n number) valid() bool          { return !n.failed && n.value >= 0 }
func Method(s string) bool            { return parse(s).valid() }
func Constant(int) bool               { return parse("NaN").failed }
func Discard(s string) int            { strconv.ParseFloat(s, 64); return len(s) }
func ErrorOnly(s string) bool         { _, e := strconv.ParseFloat(s, 64); return e == nil }
func OtherWidth(s string) bool        { _, e := strconv.ParseFloat(s, 32); return e == nil }
func Dynamic(s string, bits int) bool { _, e := strconv.ParseFloat(s, bits); return e == nil }
func Detail(s string) bool {
	_, e := strconv.ParseFloat(s, 64)
	return e != nil && e.(*strconv.NumError).Err == strconv.ErrRange
}

func Read(s string) (float64, error) { return strconv.ParseFloat(s, 64) }
func ErrorText(s string) string {
	_, e := Read(s)
	if e != nil {
		return e.Error()
	}
	return ""
}
func EqualErrors(s string) bool {
	_, e := Read(s)
	_, f := Read(s)
	return e == f
}
func RangeError(s string) bool {
	_, e := Read(s)
	return errors.Is(e, strconv.ErrRange)
}
func First(s string) bool {
	_, e := strconv.ParseFloat(s[:1], 64)
	return e == nil
}
