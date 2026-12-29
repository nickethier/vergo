package nillists

import (
	"bytes"
	"maps"
	"slices"
	"strings"
)

func List(xs []int) bool                 { return xs == nil }
func Bytes(xs []byte) bool               { return xs != nil }
func Words(xs []string) bool             { return nil == xs }
func Map(m map[string]int) bool          { return m != nil }
func Lengths(xs []int) (bool, bool, int) { return xs == nil, len(xs) == 0, len(xs) }

func first(xs []int, or int) int {
	if xs == nil {
		return or
	}
	if len(xs) == 0 {
		return -or
	}
	return xs[0]
}

func Calls(xs []int, n int) (int, int, int, int) {
	return first(xs, n), first(nil, n), first([]int{}, n), first(make([]int, 0, 3), n)
}

func Cut(xs []int, n int) (int, int, int) {
	return first(xs[:0], n), first(xs[len(xs):], n), first(xs[:0:0], n)
}

func Grown(xs, ys []int, n int) (int, int, int) {
	return first(append(xs, ys...), n), first(append([]int{}, ys...), n), first(append([]int(nil), ys...), n)
}

func AppendNil(xs []int, n int) int { return first(append(xs, []int(nil)...), n) }

func AppendTwo(xs []int, n int) int { return first(append(append(xs, n), xs...), n) }

func small(xs []int, most int) []int {
	var out []int
	for _, x := range xs {
		if x < most {
			out = append(out, x)
		}
	}
	return out
}

func Small(xs []int, most int) (bool, int) {
	out := small(xs, most)
	return out == nil, len(out)
}

func smallMade(xs []int, most int) []int {
	out := make([]int, 0, len(xs))
	for _, x := range xs {
		if x < most {
			out = append(out, x)
		}
	}
	return out
}

func SmallMade(xs []int, most int) (bool, int) {
	out := smallMade(xs, most)
	return out == nil, len(out)
}

func SmallCut(xs []int, most int) (bool, int) {
	out := small(xs, most)
	out = out[:0]
	return out == nil, len(xs)
}

func Reset(xs []int) (bool, int) {
	var out []int
	for _, x := range xs {
		if x == 0 {
			out = out[:0]
			continue
		}
		out = append(out, x)
	}
	return out == nil, len(out)
}

func Extend(xs, ys []int) (bool, int) {
	for _, y := range ys {
		if y > 2 {
			xs = append(xs, y)
		}
	}
	return xs == nil, len(xs)
}

func Drain(xs []int) bool {
	for len(xs) > 0 {
		xs = xs[1:]
	}
	return xs == nil
}

func Choose(n int, xs []int) (bool, bool) {
	var out []int
	switch {
	case n > 3:
		out = []int{}
	case n > 1:
		out = xs
	case n > 0:
		out = xs[:0]
	}
	return out == nil, len(out) == 0
}

func pick(n int, xs []int) ([]int, bool) {
	if n == 0 {
		return nil, false
	}
	if n == 1 {
		return []int{}, true
	}
	return xs, true
}

func Pick(n int, xs []int) (bool, bool, int) {
	out, ok := pick(n, xs)
	if out == nil {
		return true, ok, first(out, 5)
	}
	return false, ok, first(out, 6)
}

func Results(n int, xs []int) []int {
	out, _ := pick(n, xs)
	if out == nil {
		return []int{n}
	}
	return out
}

type box struct {
	Name  string
	Items []int
	Tags  map[string]int
}

func (b box) empty() bool { return b.Items == nil }

func Field(b box) (bool, bool) { return b.empty(), len(b.Items) == 0 }

func FieldMap(b box) (bool, int) { return b.Tags == nil, len(b.Tags) }

func FieldBoth(b box) (bool, bool) { return b.Items == nil, b.Tags == nil }

func Literals(xs []int, n int) (bool, bool, bool, bool) {
	return box{}.empty(), box{Items: xs}.empty(), box{Items: []int{}}.empty(), box{Name: "x", Items: xs[:0]}.empty()
}

func (b *box) add(x int) {
	if b.Items == nil {
		b.Items = make([]int, 0, 4)
	}
	if x > 0 {
		b.Items = append(b.Items, x)
	}
}

func Lazy(x, y int) (bool, int) {
	var b box
	b.add(x)
	b.add(y)
	return b.Items == nil, len(b.Items)
}

func LazyInput(b box, x int) (bool, int) {
	b.add(x)
	return b.Items == nil, len(b.Items)
}

func Return(b box, x int) box {
	if b.Items == nil {
		b.Items = []int{x}
	}
	b.Tags = nil
	return b
}

type group struct {
	Boxes []box
	Main  box
}

func Nested(g group) (bool, int) {
	n := 0
	for _, b := range g.Boxes {
		if b.Items == nil {
			n++
		}
	}
	return g.Main.Items == nil && g.Boxes == nil, n
}

func Inner(xs [][]int) int {
	n := 0
	for _, x := range xs {
		if x == nil {
			n++
		}
	}
	return n
}

func Clone(xs []int) (bool, bool) { return slices.Clone(xs) == nil, slices.Clone(xs[:0]) == nil }

func CloneBytes(xs []byte) bool { return bytes.Clone(xs) == nil }

func CloneMap(m map[string]int) bool { return maps.Clone(m) == nil }

func CloneSorted(xs []int) (bool, int) {
	out := slices.Clone(xs)
	slices.Sort(out)
	return out == nil, first(out, 7)
}

func CloneChange(m map[string]int) (bool, int) {
	out := maps.Clone(m)
	if out == nil {
		out = map[string]int{}
	}
	out["x"] = 1
	return m == nil, len(out)
}

func Runes(s string) (bool, int) {
	r := []rune(s)
	return r == nil, len(r)
}

func RunesSet(s string) (bool, int) {
	r := []rune(s)
	if len(r) > 0 {
		r[0] = 'x'
	}
	return r == nil, len(r)
}

func Convert(s string) (bool, int) {
	b := []byte(s)
	return b == nil, len(b)
}

func Split(s string) (bool, int) {
	parts := strings.Split(s, ",")
	return parts == nil, len(parts)
}

func Fields(s string) (bool, int) {
	parts := strings.Fields(s)
	return parts == nil, len(parts)
}

func Keys(m map[string]int) (bool, int) {
	keys := slices.Sorted(maps.Keys(m))
	return keys == nil, len(keys)
}

func Collect(m map[string]int) (bool, int) {
	keys := make([]string, 0, len(m))
	for k := range m {
		keys = append(keys, k)
	}
	slices.Sort(keys)
	return keys == nil, len(keys)
}

func rest(xs ...int) bool { return xs == nil }

func Variadic(xs []int, n int) (bool, bool, bool) { return rest(), rest(n), rest(xs...) }

func Down(xs []int, n int) int {
	if xs == nil {
		return n
	}
	if len(xs) == 0 {
		return Down(nil, n+1)
	}
	return Down(xs[1:], n+1)
}

func MakeMap(n int) (bool, int) {
	var m map[int]int
	if n > 2 {
		m = map[int]int{}
	}
	if n > 4 {
		m[n] = n
	}
	return m == nil, len(m)
}

func Shared(xs []int, n int) (bool, int) {
	ys := xs
	if n > 2 {
		ys = nil
	}
	if ys == nil && xs != nil {
		return true, len(xs)
	}
	return ys == nil, len(ys)
}

func Twice(s string) (bool, bool) {
	var parts []string
	for range 3 {
		if s == "a" {
			parts = append(parts, s)
		}
	}
	other := parts
	if len(s) > 4 {
		other = []string{}
	}
	return parts == nil, other == nil
}

func Named(xs []int) bool {
	type list []int
	return list(xs) == nil
}

func Closure(xs []int) bool {
	f := func(ys []int) bool { return ys == nil }
	return f(xs)
}

func Captured(xs []int) bool {
	f := func() bool { return xs == nil }
	return f()
}

func generic[T any](xs []T) (bool, []T) {
	if xs == nil {
		return true, nil
	}
	return false, append([]T{}, xs...)
}

func Generic(xs []int, ws []string) (bool, bool, bool, bool) {
	a, ys := generic(xs)
	b, vs := generic(ws)
	return a, ys == nil, b, vs == nil
}
