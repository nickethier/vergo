package helpers

import (
	"cmp"
	"slices"
	"sort"
)

// These use copy, or change a part of a list.

func insertAt(xs []int, i, v int) []int {
	xs = append(xs, 0)
	copy(xs[i+1:], xs[i:])
	xs[i] = v
	return xs
}
func removeAt(xs []int, i int) []int {
	copy(xs[i:], xs[i+1:])
	return xs[:len(xs)-1]
}
func insertSorted(xs []int, v int) []int {
	i := 0
	for i < len(xs) && xs[i] < v {
		i++
	}
	return insertAt(xs, i, v)
}
func prefixed(p string, k []byte) []byte {
	out := make([]byte, len(p)+len(k))
	copy(out[copy(out, p):], k)
	return out
}
func frame(kind byte, body []byte) []byte {
	out := make([]byte, 3+len(body))
	out[0] = kind
	out[1], out[2] = byte(len(body)>>8), byte(len(body))
	copy(out[3:], body)
	return out
}
func leaky(xs []int) []int    { xs[0] = 1; return xs }
func extends(xs []int, v int) { ys := append(xs, v); ys[0]++ }
func pointer(xs []int) *int   { return &xs[0] }
func setBy(xs []int, f func(int) int) {
	for i := range xs {
		xs[i] = f(i)
	}
}

func InsertAt(x []int, i int) int { y := slices.Clone(x); y = insertAt(y, i, 7); return sum(y) }
func InsertOld(x []int, i int) int {
	y := append(make([]int, 0, 9), x...)
	z := insertAt(y, i, 7)
	return sum(y) + 3*sum(z)
}
func InsertSame(x []int, i int) int { z := insertAt(x, i, 7); return sum(z) }
func InsertSorted(x []int) int {
	var y []int
	for _, v := range x {
		y = insertSorted(y, v)
	}
	return sum(y)
}
func RemoveAt(x []int, i int) int { y := slices.Clone(x); y = removeAt(y, i); return sum(y) }
func RemoveOld(x []int, i int) int {
	y := slices.Clone(x)
	z := removeAt(y, i)
	return sum(y) + 3*sum(z)
}
func RemoveIn(x []int, i int) int        { x = removeAt(x, i); return sum(x) }
func Prefixed(p string, k []byte) string { return string(prefixed(p, k)) }
func Frame(kind byte, b []byte) string   { return string(frame(kind, b)) }
func CopyShort(x, z []int) int           { y := slices.Clone(x); n := copy(y, z); return n*100 + sum(y) }
func CopyPart(x, z []int, i, j int) int {
	y := slices.Clone(x)
	n := copy(y[i:j], z)
	return n*100 + sum(y)
}
func CopyPartIn(x, z []int, i, j int) int {
	y := append(slices.Clone(x), 1, 2, 3)
	n := copy(y[i&1:j&3], z[:i&1])
	return n*100 + sum(y)
}
func CopyAhead(x []int) int { y := append(slices.Clone(x), 1, 2, 3); copy(y[1:], y); return sum(y) }
func CopyBack(x []int) int  { y := append(slices.Clone(x), 1, 2, 3); copy(y, y[1:]); return sum(y) }
func CopyName(x []int) int {
	y := append(slices.Clone(x), 1, 2, 3)
	z := y
	copy(y[1:], y)
	return sum(z)
}
func CopyTwice(x []int) int {
	y := append(slices.Clone(x), 1, 2, 3)
	return copy(y[1:], y)*10 + copy(y, y[2:]) + sum(y)
}
func CopyRead(x []int) int { y := append(slices.Clone(x), 1, 2, 3); return y[0]*10 + copy(y, y[2:]) }
func CopyAfter(x []int) int {
	y := append(slices.Clone(x), 1, 2, 3)
	a, b := copy(y, y[2:]), y[0]
	return a*10 + b
}
func CopyArgs(x []int) int {
	y := append(slices.Clone(x), 1, 2, 3)
	return two(copy(y[1:], y), copy(y, y[1:]), sum(y))
}
func CopyEmpty(x []int) bool { var y []int; copy(y, x); return y == nil }
func CopyKeep(x []int) int {
	y := append(slices.Clone(x), 1, 2, 3)
	f := func() int { return y[1] }
	copy(y[1:], y)
	return f() + sum(y)
}
func CopyLoop(x []int) int {
	y := append(slices.Clone(x), 1, 2, 3)
	for i := range y {
		copy(y[i:], y)
	}
	return sum(y)
}
func CopyRange(x []int) int {
	y := append(slices.Clone(x), 1, 2, 3)
	n := 0
	for i, v := range y {
		copy(y[1:], y)
		n += v * i
	}
	return n
}
func CopyField(x []int) int {
	b := box{xs: append(slices.Clone(x), 1, 2)}
	c := b
	copy(b.xs[1:], b.xs)
	return sum(b.xs) + len(c.xs)
}
func CopyOther(x []int) int {
	b := box{xs: append(slices.Clone(x), 1, 2)}
	c := b
	copy(b.xs[1:], b.xs)
	return sum(b.xs) + sum(c.xs)
}
func CopyArray(x []int) int    { var a [3]int; copy(a[:], x); return a[0] + a[2] }
func CopyInput(x, z []int) int { copy(x, z); return sum(x) }

func SortPart(x []int, i int) int {
	y := append(slices.Clone(x), 5, 4)
	slices.Sort(y[i:])
	return sum(y)
}
func SortHead(x []int, i int) int {
	y := append(slices.Clone(x), 5, 4)
	if i > len(y) {
		return -1
	}
	sort.Ints(y[:i])
	return sum(y)
}
func SortName(x []int) int {
	y := append(slices.Clone(x), 5, 4)
	z := y
	slices.Sort(y[1:])
	return sum(z)
}
func SortFuncPart(x []int) int {
	y := append(slices.Clone(x), 5, 4)
	slices.SortFunc(y[1:], func(a, b int) int { return cmp.Compare(b, a) })
	return sum(y)
}
func SortFuncSees(x []int) int {
	y := append(slices.Clone(x), 5, 4)
	slices.SortFunc(y[1:], func(a, b int) int { return cmp.Compare(a, y[1]) })
	return sum(y)
}
func SortFuncWhole(x []int) int {
	y := append(slices.Clone(x), 5, 4)
	slices.SortFunc(y, func(a, b int) int { return cmp.Compare(a+y[0], b+y[0]) })
	return sum(y)
}
func Leaky(x []int) int {
	y := append(slices.Clone(x), 5, 4)
	z := leaky(y[1:])
	z[0] = 9
	return sum(y)
}
func Extends(x []int) int { y := append(slices.Clone(x), 5, 4); extends(y[:1], 9); return sum(y) }
func PointerOf(x []int) int {
	y := append(slices.Clone(x), 5, 4)
	p := pointer(y[1:])
	*p = 9
	return sum(y)
}
func SetBySelf(x []int) int {
	y := append(slices.Clone(x), 5, 4)
	setBy(y[1:], func(i int) int { return y[i] + 1 })
	return sum(y)
}
func FillPart(x []int, i, j int) int {
	y := append(slices.Clone(x), 5, 4)
	fill(y[i:j], 9)
	return sum(y)
}
func FillLoop(x []int) int {
	y := append(slices.Clone(x), 5, 4)
	for i := range y {
		fill(y[i:i+1], i)
	}
	return sum(y)
}
func Deferring(x []int) (n int) {
	y := append(slices.Clone(x), 5)
	defer func() { recover(); n = y[0] }()
	stops(y[:1])
	return 1
}
func stops(xs []int) { xs[0] = 8; xs[1] = 3 }
func SwapPart(x []int) int {
	y := append(slices.Clone(x), 5, 4, 3)
	swap(y[1:], 0, len(y)-2)
	return sum(y)
}
func Quick(x []int) int {
	y := append(slices.Clone(x), 5, 4)
	i := partition(y)
	if i > 0 {
		partition(y[:i])
	}
	return sum(y)
}
func FieldPart(x []int) int {
	b := box{xs: append(slices.Clone(x), 5, 4)}
	fill(b.xs[1:], 2)
	return sum(b.xs)
}
func FieldPartOther(x []int) int {
	b := box{xs: append(slices.Clone(x), 5, 4)}
	c := b.xs
	fill(b.xs[1:], 2)
	return sum(c)
}
