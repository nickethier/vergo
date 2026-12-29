package helpers

import (
	"slices"
	"strings"
)

func appendSet(xs []int) int { xs = append(xs, 1); xs[0] = 50; return len(xs) }
func maybeNew(xs []int) int {
	if len(xs) < 2 {
		xs = []int{1, 2}
	}
	xs[0] = 60
	return xs[0]
}
func shift(a, b []int) int { a = a[1:]; a[0] = 9; b[0] += a[0]; return b[0] }
func setAll(v int, xs ...int) int {
	for i := range xs {
		xs[i] = v
	}
	return len(xs)
}
func id(xs []int) []int { return xs }
func pick(a, b []int, first bool) []int {
	if first {
		return a
	}
	return b
}
func shout(b []byte) {
	for i, c := range b {
		if 'a' <= c && c <= 'z' {
			b[i] = c - 32
		}
	}
}
func search(xs []int, v int) (at int, ok bool) {
outer:
	for i := range xs {
		for j := range i {
			if xs[j] == v {
				continue outer
			}
			if xs[i] == v+1 {
				at, ok = i, true
				xs[j]--
				break outer
			}
		}
		xs[i]++
	}
	return
}
func three(xs []int) (int, int, []int) { slices.Reverse(xs); return xs[0], len(xs), xs[1:] }
func pass(xs []int) (int, int, []int)  { return three(xs) }
func partition(xs []int) int {
	p, i := xs[len(xs)-1], 0
	for j := 0; j < len(xs)-1; j++ {
		if xs[j] < p {
			swap(xs, i, j)
			i++
		}
	}
	swap(xs, i, len(xs)-1)
	return i
}
func insertion(xs []int) {
	for i := 1; i < len(xs); i++ {
		for j := i; j > 0 && xs[j] < xs[j-1]; j-- {
			swap(xs, j, j-1)
		}
	}
}
func rotate(xs []int, n int) {
	if len(xs) == 0 {
		return
	}
	n = (n&7 + len(xs)) % len(xs)
	slices.Reverse(xs[:n])
	slices.Reverse(xs[n:])
	slices.Reverse(xs)
}
func ofTwo(b box, xs []int) int { slices.Sort(xs); return b.xs[0] }

func AppendSet(x []int) int {
	y := append(make([]int, 0, 8), x...)
	y = append(y, 7)
	n := appendSet(y)
	return n + sum(y)
}
func AppendSetFull(x []int) int { y := []int{x[0], 2}; n := appendSet(y); return n + sum(y) }
func AppendSetOnly(x []int) int {
	y := append(make([]int, 0, 8), x...)
	y = append(y, 7)
	return appendSet(y)
}
func MaybeNew(x []int) int { y := slices.Clone(x); n := maybeNew(y); return n + sum(y) }
func Shift(x []int) int    { y := append(slices.Clone(x), 1, 2); return shift(y, y) }
func ShiftRead(x []int) int {
	y := append(slices.Clone(x), 1, 2)
	n := shift(y, slices.Clone(y))
	return n + sum(y)
}
func Variadic(x []int) int {
	y := append(slices.Clone(x), 1, 2)
	n := setAll(4, y...)
	return n + sum(y)
}
func VariadicNew(x []int) int {
	y := append(slices.Clone(x), 1, 2)
	n := setAll(4, y[0], y[1])
	return n + sum(y)
}
func Identity(x []int) int { y := append(slices.Clone(x), 1, 2); z := id(y); sorted(z); return sum(y) }
func Picked(x []int, b bool) int {
	y, z := append(slices.Clone(x), 1, 2), []int{4, 3}
	sorted(pick(y, z, b))
	return sum(y)*2 + sum(z)
}
func PickedInline(x []int, b bool) int {
	y, z := append(slices.Clone(x), 1, 2), []int{4, 3}
	w := y
	if b {
		w = z
	}
	sorted(w)
	return sum(y)*2 + sum(z)
}
func Shout(s string) string    { b := []byte(s); shout(b); return string(b) }
func ShoutOld(b []byte) string { c := slices.Clone(b); s := string(c); shout(c); return s + string(c) }
func Search(x []int, v int) int {
	y := append(slices.Clone(x), 1, 2)
	at, ok := search(y, v)
	if ok {
		return at + sum(y)
	}
	return -sum(y)
}
func SearchIf(x []int, v int) int {
	y := append(slices.Clone(x), 1, 2)
	if at, ok := search(y, v); ok {
		return at + sum(y)
	} else if at, ok = search(y, v+1); ok {
		return at - sum(y)
	}
	return -sum(y)
}
func Pass(x []int) int { y := append(slices.Clone(x), 1, 2); a, b, c := pass(y); return a + b + sum(c) }
func Partition(x []int) int {
	y := append(slices.Clone(x), 1, 2)
	i := partition(y)
	return i*1000 + sum(y)
}
func Insertion(x []int) int     { y := append(slices.Clone(x), 1, 2); insertion(y); return sum(y) }
func Rotate(x []int, n int) int { y := append(slices.Clone(x), 1, 2); rotate(y, n); return sum(y) }
func ForPost(x []int) int {
	y := append(slices.Clone(x), 1, 2)
	n := 0
	for i := 0; i < 3; addFirst(y) {
		i++
		n += y[0]
	}
	return n
}
func ForCond(x []int) int {
	y := append(slices.Clone(x), 1, 2)
	n := 0
	for addFirst(y)&3 != 0 {
		n += y[0]
	}
	return n
}
func Switch(x []int) int {
	y := append(slices.Clone(x), 1, 2)
	switch addFirst(y) & 3 {
	case 0:
		return y[0]
	case y[1] & 3:
		addFirst(y)
		fallthrough
	default:
		addFirst(y)
	}
	return sum(y)
}
func Literal(x []int) int {
	y := append(slices.Clone(x), 1, 2)
	f := func() int { return addFirst(y) }
	a := f()
	b := f()
	return a*10 + b + sum(y)
}
func LiteralSets(x []int) int {
	y := append(slices.Clone(x), 1, 2)
	f := func() { sorted(y); y = append(y, 0) }
	f()
	f()
	return sum(y)
}

type Case struct {
	Xs []int
	N  int
}

func Boxes(x []int) int {
	bs := []box{{xs: slices.Clone(x)}, {xs: []int{3, 2}}}
	for _, b := range bs {
		sorted(b.xs)
	}
	return sum(bs[0].xs) + sum(bs[1].xs)
}
func BoxesAt(x []int) int {
	bs := []box{{xs: []int{x[0], 1}}, {xs: []int{3, 2}}}
	sorted(bs[1].xs)
	return sum(bs[0].xs) + sum(bs[1].xs)
}
func BoxOther(x []int) int {
	b := box{xs: append(slices.Clone(x), 1)}
	c := b
	sorted(b.xs)
	return sum(c.xs)
}
func BoxOtherLater(x []int) int {
	b := box{xs: append(slices.Clone(x), 1)}
	sorted(b.xs)
	c := b
	return sum(c.xs) + sum(b.xs)
}
func BoxSelf(x []int) int { b := box{xs: append(slices.Clone(x), 1)}; return ofTwo(b, b.xs) }
func BoxAgain(x []int) int {
	b := box{xs: append(slices.Clone(x), 1)}
	b.xs = unique(b.xs)
	b.xs = grow(b.xs, 4)
	return sum(b.xs)
}
func BoxReplaced(x []int) int {
	b := box{xs: append(slices.Clone(x), 1)}
	old := b.xs
	b.xs = append(b.xs, 5)
	sorted(b.xs)
	return sum(old)
}
func BoxInput(b Case) int {
	xs := b.Xs
	b.Xs = slices.Clone(b.Xs)
	fill(b.Xs, b.N)
	return sum(b.Xs) + 3*sum(xs)
}
func BoxPointer(x []int) int {
	b := &box{xs: append(slices.Clone(x), 1)}
	sorted(b.xs)
	swap(b.xs, 0, 1)
	return sum(b.xs)
}
func BoxNil(x []int) int {
	var b *box
	if len(x) > 2 {
		b = &box{xs: x}
	}
	return firstOr(b.xs, len(x))
}
func firstOr(xs []int, n int) int {
	if n == 0 {
		return 5
	}
	xs[0] = n
	return n
}

// These change the lists that they get.

func InPlace(x []int) int     { slices.Sort(x); return sum(x) }
func InPlaceFill(x []int) int { fill(x, 3); return sum(x) }
func InPlaceTwo(x []int) int {
	a := append(x, 1)
	b := append(x, 2)
	fill(x, 3)
	return sum(a)*3 + sum(b)
}
func InPlaceNil(x []int) bool                { slices.Sort(x); return x == nil }
func InPlaceCut(x []int) bool                { y := x[:0]; slices.Sort(x); return y == nil }
func InPlaceSpare(x []int) int               { y := append(x, 5); sorted(y); return sum(x) }
func InPlacePair(x, y []int) int             { sorted(x); sorted(y); return sum(x)*3 + sum(y) }
func InPlaceText(x []int, s []string) string { sorted(x); upper(s); return strings.Join(s, "") }
func InPlaceBox(x []Case) int {
	x[0].N = 4
	n := 0
	for _, b := range x {
		n += b.N
	}
	return n
}
func InPlaceBoxes(x []Case) int   { slices.Sort(x[0].Xs); return sum(x[0].Xs) }
func InPlaceArray(x [][2]int) int { x[0][1] = 7; return x[0][0] + x[len(x)-1][1] }

// Loops that keep a list after its last use.

func Loops(x []int) int {
	y := append(slices.Clone(x), 1, 2)
	z := y
	n := 0
	for i := range 3 {
		n += early(y, i)
		for j, v := range z {
			n += v * j
			addFirst(y)
		}
	}
	return n
}
func LoopsSwap(x []int) int {
	a, b := append(slices.Clone(x), 1, 2), []int{3, 4}
	for i := range 3 {
		a[0]++
		a, b = b, a
		addFirst(b)
		if i == 1 {
			sorted(a)
		}
	}
	return sum(a)*3 + sum(b)
}
func LoopsOld(x []int) int {
	y := append(slices.Clone(x), 1, 2)
	last := y
	n := 0
	for i := range 3 {
		if i > 1 {
			n += last[0]
		}
		last = y
		addFirst(y)
	}
	return n
}
func LoopsBuf(x []int) int {
	buf := make([]int, 0, 4)
	var all [][]int
	for i := range 3 {
		all = append(all, merge(x, []int{i}, buf[:0]))
	}
	return sum(all[0]) + sum(all[2])
}
func LoopsGrow(x []int) int {
	y := make([]int, 0, 16)
	for _, v := range x {
		y = grow(y, v)
		addFirst(y)
	}
	return sum(y)
}
func LoopsGrowOld(x []int) int {
	y := make([]int, 0, 16)
	n := 0
	for _, v := range x {
		z := grow(y, v)
		n += sum(y) + sum(z)
		if v > 0 {
			y = z
		}
	}
	return n
}
