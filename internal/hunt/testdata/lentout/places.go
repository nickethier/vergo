package lentout

// Lists that change in place and code from outside.

import "strconv"

type U interface {
	Save(b []int) error
	Bytes(b []byte) int
	Boxes(bs []crate) int
	Box(b *crate) int
	Each(f func(x int) bool) error
}
type crate struct {
	Xs []int
	N  int
}

func positive(xs []int) []int {
	out := xs[:0]
	for _, x := range xs {
		if x > 0 {
			out = append(out, x)
		}
	}
	return out
}
func lift(b *crate, n int) { b.N += n; b.Xs = append(b.Xs, n) }

func FilterThen(s U, a, b int) int {
	xs := []int{a, b, 3}
	ys := positive(xs)
	s.Save(xs)
	return ys[0]
}
func FilterThen2(s U, a, b int) int {
	xs := []int{a, b, 3}
	ys := positive(xs)
	s.Save(ys)
	return xs[0]
}
func FilterOK(s U, xs []int) int {
	ys := positive(append([]int(nil), xs...))
	n := len(ys)
	s.Save(ys)
	return n
}
func ElemXs(s U, a int) int {
	bs := []crate{{Xs: []int{a}}, {N: 1}}
	s.Save(bs[0].Xs)
	return bs[0].Xs[0]
}
func ElemXs2(s U, a int) int {
	bs := []crate{{Xs: []int{a}}, {N: 1}}
	ys := bs[0].Xs
	s.Boxes(bs)
	return ys[0]
}
func ElemLast(s U, a int) int {
	bs := []crate{{Xs: []int{a}}, {N: 1}}
	last := &bs[1]
	last.Xs = append(last.Xs, a)
	s.Box(last)
	return bs[1].N
}
func ElemOther(s U, a int) int {
	bs := []crate{{Xs: []int{a}}, {N: 1}}
	last := &bs[1]
	last.Xs = append(last.Xs, a)
	s.Save(last.Xs)
	return bs[1].N + bs[0].Xs[0]
}
func Moved(s U, a int) int {
	bs := []crate{{Xs: []int{a}}, {N: 1}}
	bs[1].Xs = bs[0].Xs
	s.Save(bs[1].Xs)
	return bs[0].Xs[0]
}
func LiftIn(s U, a int) int {
	b := crate{}
	_ = s.Each(func(x int) bool { lift(&b, x); return b.N < 100 })
	return b.N*3 + len(b.Xs)
}
func LiftBefore(s U, a int) int {
	b := crate{N: a}
	lift(&b, 2)
	s.Save(b.Xs)
	return b.N + len(b.Xs)
}
func LiftBeforeRead(s U, a int) int {
	b := crate{N: a}
	lift(&b, 2)
	s.Save(b.Xs)
	return b.Xs[0]
}
func Rows(s U, a int) int {
	bs := []crate{{}, {}}
	_ = s.Each(func(x int) bool {
		last := &bs[x&1]
		last.Xs = append(last.Xs, x)
		last.N++
		return true
	})
	return bs[0].N*10 + bs[1].N + len(bs[1].Xs)
}
func Swap(s U, a, b int) int {
	xs := []int{a, b}
	_ = s.Each(func(x int) bool { xs[0], xs[1] = xs[1], x; return true })
	return xs[0]*3 + xs[1]
}
func Buf(s U, a int) int {
	var buf [20]byte
	b := strconv.AppendInt(buf[:0], int64(a), 10)
	s.Bytes(b)
	return int(buf[0])
}
func Buf2(s U, a int) int {
	var buf [20]byte
	b := strconv.AppendInt(buf[:0], int64(a), 10)
	n := s.Bytes(b)
	return n + len(b)
}
func Param(s U, b *crate) int {
	if b == nil {
		return 0
	}
	lift(b, 1)
	s.Save(b.Xs)
	return b.N
}
func ParamRead(s U, b *crate) int {
	if b == nil {
		return 0
	}
	s.Box(b)
	return b.N
}
func ParamTwo(s U, b, c *crate) int {
	if b == nil || c == nil {
		return 0
	}
	s.Box(b)
	return c.N
}
func ParamXs(s U, b *crate, xs []int) int {
	if b == nil || len(xs) == 0 {
		return 0
	}
	s.Save(b.Xs)
	return xs[0]
}
func WriteAfter(s U, a int) int {
	xs := []int{a, 2}
	s.Save(xs)
	xs[0] = 5
	return xs[0]
}
func Batches(s U, xs []int) int {
	n := 0
	buf := make([]int, 0, 4)
	for _, x := range xs {
		buf = append(buf, x)
		if len(buf) == 2 {
			n += buf[0]
			s.Save(buf)
			buf = buf[:0]
		}
	}
	return n
}
