// Package inserts has calls of slices.Insert and slices.Compact. Go may change the
// argument in place, so code that reads it later is rejected.
package inserts

import "slices"

type T struct{ A, B int8 }

func mk(xs []int, room int) []int {
	out := make([]int, 0, len(xs)+room&7)
	for _, x := range xs {
		out = append(out, x)
	}
	return out
}
func In(xs []int, i, v int) []int           { return slices.Insert(xs, i, v) }
func InNew(xs []int, i, v int) []int        { return slices.Insert(slices.Clone(xs), i, v) }
func InMany(xs []int, i int, v []int) []int { return slices.Insert(slices.Clone(xs), i, v...) }
func InNone(xs []int, i int) []int          { return slices.Insert(slices.Clone(xs), i) }
func InSelf(xs []int, i int) []int          { c := slices.Clone(xs); return slices.Insert(c, i, c...) }
func InPart(xs []int, i, room int) []int    { c := mk(xs, room); return slices.Insert(c, i&3, c[1:]...) }
func OldAfter(xs []int, i, v, room int) int {
	c := mk(xs, room)
	d := slices.Insert(c, i, v)
	return len(d)*100 + c[0]
}
func OldTail(xs []int, v, room int) (int, int) {
	c := mk(xs, room)
	d := slices.Insert(c, 1, v)
	return c[1], d[1]
}
func NoneThenSet(xs []int, room, v int) int {
	c := mk(xs, room)
	d := slices.Insert(c, 0)
	c[0] = v
	return d[0]
}
func ManyThenSet(xs, vs []int, room, v int) int {
	c := mk(xs, room)
	d := slices.Insert(c, len(c), vs...)
	c[0] = v
	return d[0]
}
func SetThenOld(xs []int, room, v int) int {
	c := mk(xs, room)
	d := slices.Insert(c, len(c), 5)
	d[0] = v
	return c[0]
}
func Twice(xs []int, room int) (int, int) {
	c := mk(xs, room)
	a := slices.Insert(c, len(c), 1)
	b := slices.Insert(c, len(c), 2)
	return a[len(c)], b[len(c)]
}
func Loop(xs []int) []int {
	var out []int
	for _, x := range xs {
		i, _ := slices.BinarySearch(out, x)
		out = slices.Insert(out, i, x)
	}
	return out
}
func Comp(xs []int) []int     { return slices.Compact(slices.Clone(xs)) }
func CompSort(xs []int) []int { c := slices.Clone(xs); slices.Sort(c); return slices.Compact(c) }
func CompIn(xs []int) []int   { return slices.Compact(xs) }
func CompOld(xs []int) (int, int) {
	c := slices.Clone(xs)
	d := slices.Compact(c)
	return c[len(c)-1], len(d)
}
func CompSet(xs []int, v int) int {
	c := slices.Clone(xs)
	d := slices.Compact(c)
	c[0] = v
	return d[0]
}
func CompSetNew(xs []int, v int) int {
	c := slices.Clone(xs)
	d := slices.Compact(c)
	d[0] = v
	return c[0]
}
func CompFn(xs []int, k int) []int {
	return slices.CompactFunc(slices.Clone(xs), func(a, b int) bool { return a&k == b&k })
}
func CompOrder(xs []int) (int, int) {
	n, first := 0, 0
	d := slices.CompactFunc(slices.Clone(xs), func(a, b int) bool {
		n = n*3 + a - b
		if first == 0 {
			first = a
		}
		return a < b
	})
	return n, first + len(d)
}
func CompDrop(xs []int) []int  { c := slices.Clone(xs); slices.Compact(c); return c }
func CompDropLen(xs []int) int { c := slices.Clone(xs); slices.Compact(c); return len(c) }
func CompFloat(a, b int8) int {
	x, y := float64(a), float64(b)
	return len(slices.Compact([]float64{x, y, y, x, 0, -x}))
}
func CompText(xs []string) []string { return slices.Compact(slices.Clone(xs)) }
func CompRec(a, b, c, d int8) int {
	ts := slices.Compact([]T{{a, b}, {c, d}, {a, b}, {a, b}})
	return len(ts)*1000 + int(ts[len(ts)-1].A)
}
func InText(xs []string, i int, v string) []string { return slices.Insert(slices.Clone(xs), i, v) }
func InField(xs []int, i, v int) int {
	q := struct{ Items []int }{slices.Clone(xs)}
	q.Items = slices.Insert(q.Items, i, v)
	return q.Items[i]*3 + len(q.Items)
}
func Both(xs []int, i, v int) []int { return slices.Compact(slices.Insert(slices.Clone(xs), i, v)) }
func Sub(xs []int, v int) (int, int) {
	c := slices.Clone(xs)
	d := slices.Insert(c[:1], 1, v)
	return c[1], d[1]
}
func FnValue(xs []int) int {
	f := slices.Compact[[]int]
	return len(f(slices.Clone(xs)))
}

func Same(xs []int) []int   { return slices.Clone(xs) }
func Sorted(xs []int) []int { return slices.Sorted(slices.Values(xs)) }
