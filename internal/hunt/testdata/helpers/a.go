// Package helpers calls functions that change a list of their caller.
package helpers

import (
	"slices"
	"sort"
	"strings"
)

type item struct {
	n   int
	tag string
	sub [2]int8
}

type days []int

func (d days) order()         { slices.Sort(d) }
func (d days) put(i, v int)   { d[i%len(d)] = v }
func (d days) lowest() int    { d.order(); return d[0] }
func sorted(in []int) []int   { slices.Sort(in); return in }
func unique(in []int) []int   { slices.Sort(in); return slices.Compact(in) }
func reversed(in []int) []int { slices.Reverse(in); return in }
func fill(xs []int, v int) {
	for i := range xs {
		xs[i] = v
	}
}
func swap(xs []int, i, j int)   { xs[i], xs[j] = xs[j], xs[i] }
func first(xs []int, v int) int { xs[0] = v; return v }
func addFirst(xs []int) int     { xs[0]++; return xs[0] }
func reverse(xs []string) {
	for i, j := 0, len(xs)-1; i < j; i, j = i+1, j-1 {
		xs[i], xs[j] = xs[j], xs[i]
	}
}
func grow(xs []int, x int) []int { xs = append(xs, x); slices.Sort(xs); return xs }
func insert(xs []int, x int) []int {
	i, _ := slices.BinarySearch(xs, x)
	return slices.Insert(xs, i, x)
}
func merge(days, back, out []int) []int {
	out = out[:0]
	for _, d := range back {
		out = append(out, 30+d)
	}
	out = append(out, days...)
	slices.Sort(out)
	return out
}
func drop(xs []int, v int) []int {
	out := xs[:0]
	for _, x := range xs {
		if x != v {
			out = append(out, x)
		}
	}
	return out
}
func byTag(xs []item) {
	sort.Slice(xs, func(i, j int) bool { return xs[i].tag < xs[j].tag })
}
func bump(xs []item, by int) {
	for i := range xs {
		xs[i].n += by
		xs[i].sub[1] = int8(i)
	}
}
func upper(xs []string) []string {
	for i, x := range xs {
		if x == "" {
			return xs
		}
		xs[i] = strings.ToUpper(x)
	}
	return xs
}
func early(xs []int, v int) int {
	for i, x := range xs {
		if x == v {
			xs[i] = 0
			return i
		}
	}
	return -1
}
func twoOf(xs []int) (int, []int) { slices.Sort(xs); return len(xs), xs }
func named(xs []int) (out []int, n int) {
	out = xs
	if len(out) > 1 {
		out[0], n = out[1], 1
		return
	}
	n = len(out)
	return out, n + 1
}
func through(xs []int) []int { ys := xs; slices.Sort(ys); return ys }
func nested(xs []int) []int  { fill(xs[:len(xs)/2], 7); return sorted(xs) }
func chain(xs []int) int     { swap(xs, 0, len(xs)-1); return addFirst(xs) }
func generic[T any](xs []T, v T) {
	if len(xs) != 0 {
		xs[len(xs)-1] = v
	}
}
func change(p *[]int) { *p = append(*p, 1) }
func copyInto(dst, src []int) int {
	n := 0
	for i := range min(len(dst), len(src)) {
		dst[i] = src[i]
		n++
	}
	return n
}
func sum(xs []int) int {
	n := 0
	for i, x := range xs {
		n += x * (i + 1)
	}
	return n
}
func make3(a, b, c int) []int { return []int{a, b, c} }

// These read the list after the helper.

func SortedBoth(x []int) int { y := slices.Clone(x); sorted(y); return sum(y) }
func SortedUsed(x []int) int { y := slices.Clone(x); return sum(sorted(y)) + len(y) }
func UniqueUsed(x []int) int { y := slices.Clone(x); return sum(unique(y)) }
func UniqueTail(x []int) int { y := append(slices.Clone(x), 3, 3, 3); unique(y); return sum(y) }
func UniqueBoth(x []int) int {
	y := append(slices.Clone(x), 3, 3, 3)
	z := unique(y)
	return sum(y)*7 + sum(z)
}
func OrderSame(x []int) bool  { y := append(slices.Clone(x), 1); return y[0] == sorted(y)[0] }
func OrderLater(x []int) bool { y := append(slices.Clone(x), 1); return sorted(y)[0] == y[0] }
func OrderText(b []byte) bool { c := append(slices.Clone(b), 'x', 'a'); return string(c) == low(c) }
func low(b []byte) string     { b[0] = 'q'; return string(b) }
func OrderArgs(x []int) int {
	y := append(slices.Clone(x), 5, 1)
	return two(sum(y), addFirst(y), sum(y))
}
func two(a, b, c int) int      { return a*100 + b*10 + c }
func OrderPass(x []int) int    { y := append(slices.Clone(x), 5, 1); return pair(y, addFirst(y)) }
func pair(xs []int, n int) int { return sum(xs)*3 + n }
func OrderLit(x []int) int {
	y := append(slices.Clone(x), 5, 1)
	p := []int{y[0], addFirst(y), y[0]}
	return sum(p)
}
func OrderSum(x []int) int {
	y := append(slices.Clone(x), 5, 1)
	n := 1
	n += addFirst(y) * y[0]
	return n
}
func OrderLen(x []int) int {
	y := append(slices.Clone(x), 5, 1)
	return len(y) + len(sorted(y)) + cap(y[:1:1])
}
func OrderAnd(x []int) bool {
	y := append(slices.Clone(x), 5, 1)
	return y[0] > 3 && addFirst(y) > 5 || y[0] == 5
}
func OrderStore(x []int) int { y := append(slices.Clone(x), 5, 1); y[0] = addFirst(y); return sum(y) }
func OrderIndex(x []int) int {
	y := append(slices.Clone(x), 5, 1)
	y[len(sorted(y))-1] = y[0]
	return sum(y)
}
func OrderTuple(x []int) int {
	y := append(slices.Clone(x), 5, 1)
	a, b := addFirst(y), y[0]
	return a*10 + b
}
func OrderTwice(x []int) int {
	y := append(slices.Clone(x), 5, 1)
	return addFirst(y)*100 + addFirst(y)
}

func SecondName(x []int) int { y := slices.Clone(x); z := y; sorted(y); return sum(z) }
func SecondVar(x []int) int {
	y := slices.Clone(x)
	z := y
	z = append(z, 1)
	y = append(y, 2)
	sorted(y)
	return sum(z)
}
func SecondLoop(x []int) int {
	y := slices.Clone(x)
	z := y
	for range 2 {
		sorted(z)
		z = append(z, 0)
	}
	return sum(y)
}
func Part(x []int) int { y := append(slices.Clone(x), 5, 1); fill(y[:2], 9); return sum(y) }
func PartUsed(x []int) int {
	y := append(slices.Clone(x), 5, 1)
	z := y[:2]
	fill(z, 9)
	return sum(z) + len(y)
}
func PartSort(x []int) int  { y := append(slices.Clone(x), 5, 1); sorted(y[1:]); return sum(y) }
func PartLater(x []int) int { y := append(slices.Clone(x), 5, 1); z := y[1:]; sorted(y); return sum(z) }
func Middle(x []int) int {
	y := append(slices.Clone(x), 5, 1, 4)
	fill(y[1:2], 9)
	return y[0] + y[len(y)-1]
}

func Spare(x []int) int {
	y := append(make([]int, 0, 16), x...)
	a := grow(y, 1)
	b := grow(y, 2)
	return sum(a)*3 + sum(b)
}
func SpareOnce(x []int) int {
	y := append(make([]int, 0, 16), x...)
	y = grow(y, 1)
	y = grow(y, 2)
	return sum(y)
}
func SpareOld(x []int) int {
	y := append(make([]int, 0, 16), x...)
	z := grow(y, -100)
	return sum(y)*3 + sum(z)
}
func SpareRead(x []int) int { y := append(make([]int, 0, 16), x...); insert(y, 0); return sum(y) }
func SpareUse(x []int) int {
	y := append(make([]int, 0, 16), x...)
	slices.Sort(y)
	return sum(insert(y, 2))
}
func Buffer(x, z []int) int {
	buf := make([]int, 0, 8)
	n := 0
	for i := range 3 {
		out := merge(x, []int{i, 4}, buf[:0])
		n += sum(out)
	}
	return n
}
func BufferKept(x []int) int {
	buf := make([]int, 0, 8)
	a := merge(x, []int{1}, buf[:0])
	b := merge(x, []int{2}, buf[:0])
	return sum(a)*3 + sum(b)
}
func BufferOnce(x []int) int { buf := make([]int, 4); a := merge(x, []int{1}, buf); return sum(a) }
func BufferOld(x []int) int {
	buf := make([]int, 4)
	a := merge(x, []int{1}, buf)
	return sum(a) + sum(buf)
}
func BufferSelf(x []int) int   { y := append(slices.Clone(x), 1, 2); return sum(merge(y, y, y)) }
func BufferNil(x, z []int) int { return sum(merge(x, z, nil)) }

func Loop(x []int) int {
	y := slices.Clone(x)
	n := 0
	for i := range y {
		n += early(y, i)
		swap(y, i, 0)
	}
	return n*3 + sum(y)
}
func LoopKeep(x []int) int {
	y := append(slices.Clone(x), 4)
	last := y
	for i := range 3 {
		last = sorted(y)
		y = append(y, 1-i)
	}
	return sum(last) + sum(y)
}
func LoopRange(x []int) int {
	y := append(slices.Clone(x), 4, 2)
	n := 0
	for i, v := range y {
		n += v * i
		first(y[i:], 9)
		swap(y, 0, len(y)-1)
	}
	return n
}
func Early(x []int, v int) int { y := slices.Clone(x); i := early(y, v); return i*100 + sum(y) }
func Tuple(x []int) int        { y := slices.Clone(x); n, z := twoOf(y); return n + sum(z) + sum(y) }
func TupleCond(x []int) int {
	y := slices.Clone(x)
	if n, z := twoOf(y); n > 1 {
		return z[1] + y[0]
	}
	return sum(y)
}
func Named(x []int) int    { y := slices.Clone(x); z, n := named(y); return sum(z) + n + sum(y)*3 }
func Through(x []int) int  { y := slices.Clone(x); z := through(y); return sum(z) + 2*sum(y) }
func Nested(x []int) int   { y := slices.Clone(x); nested(y); return sum(y) }
func Chain(x []int) int    { y := append(slices.Clone(x), 3); n := chain(y); return n + sum(y)*2 }
func ChainNil(x []int) int { return chain(x) }
func Generic(x []int, s []string) string {
	y, t := slices.Clone(x), slices.Clone(s)
	generic(y, 4)
	generic(t, "z")
	return strings.Join(t, ",") + strings.Repeat("x", len(y)&3)
}
func Same(x []int) int { y := append(slices.Clone(x), 1, 2, 3); copyInto(y[1:], y); return sum(y) }
func SameWhole(x []int) int {
	y := append(slices.Clone(x), 1, 2, 3)
	n := copyInto(y, y)
	return sum(y) + n
}
func Apart(x, z []int) int {
	y := append(slices.Clone(x), 1, 2, 3)
	copyInto(y, z)
	return sum(y) + sum(z)
}
func Inputs(x, z []int) int { sorted(x); return sum(z) }
func Reset(x []int) int     { y := slices.Clone(x); swapOut(y, func() { y = nil }); return sum(y) }
func swapOut(xs []int, f func()) {
	f()
	slices.Sort(xs)
	if len(xs) > 0 {
		xs[0] = 5
	}
}
func Address(x []int) int { y := slices.Clone(x); change(&y); sorted(y); return sum(y) }
func Pointer(x []int) int { y := append(slices.Clone(x), 1); p := &y[0]; sorted(y); return *p }
func Method(x []int) int {
	y := days(append(slices.Clone(x), 6))
	n := y.lowest()
	y.put(1, 8)
	return n + sum(y)
}
func Convert(x []int) int   { y := append(slices.Clone(x), 6); days(y).order(); return sum(y) }
func MethodVal(x []int) int { y := days(append(slices.Clone(x), 6)); f := y.order; f(); return sum(y) }

type Item struct {
	N   int
	Tag string
}

func items(xs []Item) []item {
	out := []item{{n: 1, tag: "m"}}
	for _, x := range xs {
		out = append(out, item{n: x.N, tag: x.Tag})
	}
	return out
}
func Tags(xs []string) string {
	ys := []item{{tag: "m"}}
	for i, x := range xs {
		ys = append(ys, item{n: i, tag: x})
	}
	byTag(ys)
	return ys[0].tag
}
func Bumped(xs []Item, by int) int {
	ys := items(xs)
	bump(ys, by)
	bump(ys[1:], 1)
	return ys[0].n
}
func BumpedAll(xs []Item, by int) int {
	ys := items(xs)
	old := ys[0]
	bump(ys, by)
	n := old.n
	for _, y := range ys {
		n = n*3 + y.n + int(y.sub[1])
	}
	return n
}
func Upper(xs []string) string {
	ys := slices.Clone(xs)
	upper(ys)
	reverse(ys)
	return strings.Join(ys, "-")
}
func UpperIn(xs []string) string { return strings.Join(upper(slices.Clone(xs)), "-") }
func Dropped(x []int) int        { y := append(slices.Clone(x), 3, 4); z := drop(y, 3); return sum(z) }
func DroppedOld(x []int) int {
	y := append(slices.Clone(x), 3, 4)
	z := drop(y, 3)
	return sum(z) + sum(y)
}
func DroppedNil(x []int) bool { return drop(x, 1) == nil }
func SortedNil(x []int) bool  { return sorted(slices.Clone(x)) == nil }

type box struct {
	xs, ys []int
	n      int
}

func (b *box) order()        { slices.Sort(b.xs) }
func (b *box) add(x int)     { b.xs = append(b.xs, x); sorted(b.xs) }
func (b box) copied()        { slices.Sort(b.xs) }
func Box(x []int, n int) int { b := box{xs: slices.Clone(x)}; b.add(n); b.order(); return sum(b.xs) }
func BoxField(x []int) int   { b := box{xs: slices.Clone(x)}; sorted(b.xs); return sum(b.xs) }
func BoxTwo(x []int) int {
	y := slices.Clone(x)
	b := box{xs: y, ys: y}
	sorted(b.xs)
	return sum(b.ys)
}
func BoxCopy(x []int) int { b := box{xs: slices.Clone(x)}; b.copied(); return sum(b.xs) }
func BoxKeep(x []int) int { y := slices.Clone(x); b := box{xs: y}; sorted(y); return sum(b.xs) }
func BoxLater(x []int) int {
	y := slices.Clone(x)
	sorted(y)
	b := box{xs: y}
	return sum(b.xs) + sum(y)
}
func Lists(x []int) int {
	y := [][]int{slices.Clone(x), {3, 1}}
	sorted(y[1])
	return sum(y[1]) + sum(y[0])
}
func ListsKeep(x []int) int { y := slices.Clone(x); z := [][]int{y}; sorted(y); return sum(z[0]) }
func Kept(x []int) int {
	y := slices.Clone(x)
	f := func() int { return sum(y) }
	sorted(y)
	return f()
}
func KeptOld(x []int) int {
	y := append(slices.Clone(x), 2)
	f := counter(y)
	y = append(y, 9)
	sorted(y)
	return f() + sum(y)
}
func counter(xs []int) func() int { slices.Sort(xs); return func() int { return xs[0]*10 + len(xs) } }
func KeptMade(x []int) int {
	y := append(slices.Clone(x), 2)
	f := counter(y)
	y = []int{7, 7, 7}
	return f() + sum(y)
}
func Recurse(x []int) int { y := slices.Clone(x); sink(y, 0); return sum(y) }
func sink(xs []int, i int) {
	if i+1 < len(xs) {
		if xs[i] > xs[i+1] {
			swap(xs, i, i+1)
		}
		sink(xs, i+1)
	}
}
func Deferred(x []int) (n int) { y := slices.Clone(x); defer sorted(y); return sum(y) }
func DeferredIn(x []int) (n int) {
	y := append(slices.Clone(x), 1)
	defer func() { n = sum(y) }()
	sorted(y)
	return 0
}
func Mapped(x []int) int    { m := map[int][]int{1: slices.Clone(x)}; sorted(m[1]); return sum(m[1]) }
func Array(x int) int       { a := [3]int{x, 2, 1}; sorted(a[:]); return a[0]*100 + a[1]*10 + a[2] }
func ArrayPart(x int) int   { a := [3]int{x, 2, 1}; b := a; fill(a[1:], 4); return a[1] + b[1] }
func Fresh(a, b, c int) int { y := make3(a, b, c); swap(y, 0, 2); return sum(sorted(y)) }
func Assigned(x []int) int  { y := slices.Clone(x); y = unique(y); y = reversed(y); return sum(y) }
func Branch(x []int, b bool) int {
	y := append(slices.Clone(x), 3, 0)
	z := y
	if b {
		z = sorted(y)
	}
	return z[0] + y[0]
}
func Shadow(x []int) int {
	y := append(slices.Clone(x), 3, 0)
	{
		y := sorted(y)
		y = append(y, 1)
		sorted(y)
	}
	return sum(y)
}
func Panics(x []int, i int) int { y := slices.Clone(x); swap(y, i, 0); return sum(y) }
