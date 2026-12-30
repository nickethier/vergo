// Package fills makes slices and fills them with copies, completely or not.
package fills

import (
	"bytes"
	"strings"
)

type name string
type raw []byte

func Text(s string) (string, bool, int) {
	b := make([]byte, len(s))
	copy(b, s)
	return string(b), b == nil, len(b)
}

func Named(s name) string {
	b := make(raw, len(s))
	copy(b, s)
	return string(b)
}

func Capacity(s string) (int, int) {
	b := make([]byte, len(s), len(s))
	copy(b, s)
	return len(b), cap(b[:0:len(b)])
}

func Spare(s, t string) string {
	b := make([]byte, len(s), len(s)+len(t))
	copy(b, s)
	return string(b[:len(s)]) + string(b)
}

func SpareShown(s, t string) string {
	b := make([]byte, len(s), len(s)+len(t))
	copy(b, s)
	return string(b[:cap(b)])
}

func Two(a string, b []byte) (string, bool) {
	x := make([]byte, len(a)+len(b))
	copy(x[copy(x, a):], b)
	return string(x), x == nil
}

func TwoLines(a, b string) string {
	x := make([]byte, len(a)+len(b))
	copy(x, a)
	copy(x[len(a):], b)
	return string(x)
}

func Counted(a, b string) (string, int) {
	x := make([]byte, len(a)+len(b))
	n := copy(x, a)
	copy(x[n:], b)
	return string(x), n
}

func CountedAll(a, b, c string) (string, int) {
	x := make([]byte, len(a)+len(b)+len(c))
	n := copy(x, a)
	n += copy(x[n:], b)
	n += copy(x[n:], c)
	return string(x), n
}

func CountedPart(a, b, c string) (string, int) {
	x := make([]byte, len(a)+len(b)+len(c))
	n := copy(x, a)
	n += copy(x[n:], b)
	copy(x[n:], c)
	return string(x), n
}

func CountedOften(a, b, c string) (string, int) {
	x := make([]byte, len(a)+len(b)+len(c))
	n := copy(x, a)
	copy(x[n:], b)
	n += copy(x[n:], c)
	return string(x), n
}

func Three(a, b, c string) string {
	x := make([]byte, len(a)+(len(b)+len(c)))
	copy(x[copy(x, a):], b)
	copy(x[len(a)+len(b):], c)
	return string(x)
}

func Same(a string) string {
	x := make([]byte, len(a)+len(a))
	copy(x[copy(x, a):], a)
	return string(x)
}

func Numbers(a, b []int) (int, int) {
	x := make([]int, len(a)+len(b))
	copy(x[copy(x, a):], b)
	sum := 0
	for i, v := range x {
		sum += i * v
	}
	return len(x), sum
}

func Fresh(a, b []int) (int, int) {
	x := make([]int, len(a)+len(b))
	copy(x[copy(x, a):], b)
	if len(x) > 0 {
		x[0]++
	}
	sum := 0
	for _, v := range x {
		sum += v
	}
	for _, v := range a {
		sum -= v
	}
	for _, v := range b {
		sum -= v
	}
	return len(x), sum
}

// Something is left out, twice there or in another place.

func Swapped(a, b string) string {
	x := make([]byte, len(a)+len(b))
	copy(x[copy(x, b):], a)
	return string(x)
}

func Short(a, b string) string {
	x := make([]byte, len(a)+len(b))
	copy(x, a)
	return string(x)
}

func Other(a, b string) string {
	x := make([]byte, len(a))
	copy(x, b)
	return string(x)
}

func Over(a, b string) string {
	x := make([]byte, len(a)+len(b))
	copy(x, a)
	copy(x, b)
	return string(x)
}

func From(a, b string) string {
	x := make([]byte, len(a)+len(b))
	copy(x[len(b):], a)
	copy(x, b)
	return string(x)
}

func Longer(a, b string) string {
	x := make([]byte, len(a)+len(b)+1)
	copy(x[copy(x, a):], b)
	return string(x)
}

func More(a, b string) string {
	x := make([]byte, len(a)+len(b))
	copy(x[copy(x, a):], b)
	copy(x, b)
	return string(x)
}

func Shadow(a, b string) string {
	n := len(b)
	x := make([]byte, len(a)+len(b))
	copy(x, a)
	copy(x[min(n, len(x)):], b)
	return string(x)
}

func Itself(a []byte) (string, string) {
	b := a
	a = make([]byte, len(a))
	copy(a, a)
	return string(a), string(b)
}

func Assigned(a, b []byte) (string, string, string) {
	x := a
	x = make([]byte, len(a)+len(b))
	copy(x[copy(x, a):], b)
	if len(x) > 0 {
		x[0] = 'x'
	}
	return string(x), string(a), string(b)
}

type key struct {
	from, to []byte
	n        int
}

func Fields(k key, p string) (string, string, int) {
	x := make([]byte, len(p)+len(k.from))
	k.n = copy(x, p)
	copy(x[k.n:], k.from)
	y := make([]byte, len(p)+len(k.to))
	copy(y[copy(y, p):], k.to)
	return string(x), string(y), k.n
}

func Pointer(k *key, p string) string {
	y := make([]byte, len(p)+len(k.to))
	copy(y[copy(y, p):], k.to)
	return string(y)
}

// The namespaces of keys.

func interval(prefix string, key, end []byte) (from, to []byte) {
	from = make([]byte, len(prefix)+len(key))
	copy(from[copy(from, prefix):], key)
	if len(end) == 1 && end[0] == 0 {
		to = make([]byte, len(prefix))
		copy(to, prefix)
		for i := len(to) - 1; i >= 0; i-- {
			if to[i]++; to[i] != 0 {
				return from, to
			}
		}
		to = []byte{0}
	} else if len(end) >= 1 {
		to = make([]byte, len(prefix)+len(end))
		copy(to[copy(to, prefix):], end)
	}
	return from, to
}

func Interval(p, k, e string) (string, string, bool, bool) {
	a, b := interval(p, []byte(k), []byte(e))
	return string(a), string(b), a == nil, b == nil
}

func IntervalOpen(p, k string) (string, string, bool) {
	a, b := interval(p, []byte(k), []byte{0})
	return string(a), string(b), bytes.Compare(a, b) < 0
}

func IntervalLast(n uint8, k string) (string, string) {
	a, b := interval(strings.Repeat("\xff", int(n%4)), []byte(k), []byte{0})
	return string(a), string(b)
}

func Appended(a, b string) (string, string) {
	x := make([]byte, len(a)+len(b))
	copy(x[copy(x, a):], b)
	y := append(x, 'y')
	z := append(x, 'z')
	return string(y), string(z)
}

func Loop(all []string) string {
	var out []byte
	for _, s := range all {
		x := make([]byte, len(out)+len(s))
		copy(x[copy(x, out):], s)
		out = x
	}
	return string(out)
}

func Kept(a, b string) (string, string) {
	x := make([]byte, len(a)+len(b))
	copy(x[copy(x, a):], b)
	y := x
	x = make([]byte, len(y))
	copy(x, y)
	if len(x) > 0 {
		x[0] = '!'
	}
	return string(x), string(y)
}

func Shared(a, b string, n uint8) (string, int) {
	x := make([]byte, len(a)+len(b))
	k := copy(x, a)
	copy(x[k:], b)
	add := func(c byte) {
		if k++; k < len(x) {
			x[k] = c
			x = append(x, c)
		}
	}
	for i := range n % 4 {
		add('0' + i)
	}
	return string(x), k
}

func SharedNumbers(a, b []int) (int, int) {
	x := make([]int, len(a)+len(b))
	copy(x[copy(x, a):], b)
	for i := range x {
		if x = append(x, i); i > 3 {
			break
		}
		x[0] += i
	}
	sum := 0
	for _, v := range x {
		sum += v
	}
	return len(x), sum
}

func Cap(s string) (int, bool) {
	b := make([]byte, len(s))
	copy(b, s)
	return len(b), cap(b) == len(b)
}
