package joined

import (
	"errors"
	"slices"
)

// Functions that need several of the copies at once: helpers that change a list,
// methods that return their receiver, interfaces in fields, and calls that return
// lists of functions.

type item struct {
	Name string
	N    int
}

type step interface{ run(n int) int }

type add struct{ by int }

func (a *add) run(n int) int { return n + a.by }

type mul struct{ by int }

func (m *mul) run(n int) int { return n * m.by }

type box struct {
	step
	xs    []int
	items []item
	total int
}

func sorted(xs []int) []int { slices.Sort(xs); return xs }

func fill(xs []int, v int) {
	for i := range xs {
		xs[i] = v
	}
}

func swap(xs []int, i, j int) { xs[i], xs[j] = xs[j], xs[i] }

func unique(xs []int) []int { slices.Sort(xs); return slices.Compact(xs) }

func (b *box) with(xs []int) *box { b.xs = xs; return b }

func (b *box) push(n int) *box { b.xs = append(b.xs, n); return b }

func (b *box) sort() *box { sorted(b.xs); return b }

func (b *box) clear() *box { fill(b.xs, 0); return b }

func (b *box) sum() *box {
	b.total = 0
	for _, x := range b.xs {
		b.total += x
	}
	return b
}

func (b *box) setup(n int) error {
	if n == 0 {
		return errors.New("zero")
	}
	if n > 3 {
		b.step = &mul{n}
	} else {
		b.step = &add{n}
	}
	return nil
}

func checks(n int) func() []func(int) bool {
	return func() []func(int) bool {
		return append([]func(int) bool{func(x int) bool { return x > n }}, func(x int) bool { return x%2 == 0 })
	}
}

func SortThenPush(a, b, c int) int {
	x := new(box).push(a).push(b).push(c)
	sorted(x.xs)
	return x.xs[0]*100 + x.xs[2]
}

func ChainSort(a, b int) int {
	x := new(box).push(a).push(b).sort()
	return x.xs[0]*10 - x.xs[1]
}

func SharedWith(xs []int, n int) int {
	ys := slices.Clone(xs)
	x := new(box).with(ys)
	fill(ys, n)
	return x.sum().total
}

func SharedBack(n int) int {
	ys := []int{1, 2, 3}
	x := new(box).with(ys).clear()
	return ys[0] + ys[2] + x.xs[1] + n
}

func SharedLoop(n int) int {
	ys := []int{1, 2, 3}
	x := new(box).with(ys)
	for i := range ys {
		ys[i] += n
	}
	return x.xs[0]*10 + x.xs[2]
}

func PushAfterSort(xs []int, n int) int {
	ys := unique(slices.Clone(xs))
	x := new(box).with(ys).push(n)
	return len(ys)*10 + len(x.xs)
}

func PushTwice(n int) int {
	ys := make([]int, 1, 4)
	a := new(box).with(ys).push(n)
	b := new(box).with(ys).push(n + 1)
	return a.xs[1]*100 + b.xs[1]
}

func SetupThenSort(n int, xs []int) int {
	b := &box{xs: slices.Clone(xs)}
	if b.setup(n) != nil {
		return -1
	}
	sorted(b.xs)
	if len(b.xs) == 0 {
		return b.run(1)
	}
	return b.run(b.xs[0])
}

func SetupChained(n int) int {
	b := new(box).push(n).push(2)
	if err := b.setup(n); err != nil {
		return b.xs[0]
	}
	swap(b.xs, 0, 1)
	return b.run(b.xs[0])
}

func SetupTwice(n int) int {
	b := &box{}
	if b.setup(n) != nil || b.setup(n+1) != nil {
		return 0
	}
	return b.run(5)
}

func NoSetup(n int) int {
	b := new(box).push(n)
	return b.run(b.xs[0])
}

func ChecksOnSorted(xs []int, n int) int {
	ys := sorted(slices.Clone(xs))
	count := 0
	for _, c := range checks(n)() {
		for _, y := range ys {
			if c(y) {
				count++
			}
		}
	}
	return count*10 + len(ys)
}

func ChecksOnBox(a, n int) int {
	x := new(box).push(a).push(n).sort()
	count := 0
	for i, c := range checks(n)() {
		if c(x.xs[i]) {
			count += i + 1
		}
	}
	return count
}

func OrderInOne(a, b int) int {
	x := new(box).push(a).push(b)
	return x.xs[0]*10 + sorted(x.xs)[0]
}

func OrderChain(a, b int) int {
	x := new(box).push(a).push(b)
	return x.xs[0]*10 + x.sort().xs[0]
}

func OrderPush(a, b int) int {
	x := new(box).push(a)
	return len(x.xs)*10 + len(x.push(b).xs)
}

func PartOfBox(a, b, c int) int {
	x := new(box).push(a).push(b).push(c)
	fill(x.xs[1:], 7)
	return x.xs[0]*100 + x.xs[1]*10 + x.xs[2]
}

func CopyOfBox(a, b int) int {
	x := new(box).push(a).push(b)
	y := *x
	swap(y.xs, 0, 1)
	return x.xs[0]*10 + y.xs[0]
}

func CopiedBefore(a, b int) int {
	x := new(box).push(a).push(b)
	y := box{xs: slices.Clone(x.xs)}
	x.sort()
	return x.xs[0]*10 + y.xs[0]
}

func LoopPush(xs []int, n int) int {
	x := new(box)
	for _, v := range xs {
		x.push(v + n)
	}
	sorted(x.xs)
	return x.sum().total
}

func LoopSetup(xs []int, n int) int {
	total := 0
	for _, v := range xs {
		b := &box{}
		if b.setup(v) != nil {
			continue
		}
		total += b.run(n)
	}
	return total
}

func CopyInto(a, b int) int {
	x := new(box).push(a).push(b)
	buf := make([]int, 3)
	n := copy(buf[1:], x.xs)
	x.clear()
	return n*100 + buf[1]*10 + buf[2]
}

func CopyBack(a, b int) int {
	x := new(box).push(a).push(b).push(9)
	copy(x.xs[1:], x.xs)
	return x.xs[0]*100 + x.xs[1]*10 + x.xs[2]
}

func Branches(b byte, n int) int {
	var out []int
	x := new(box)
	if b&1 != 0 {
		out = append(out, n)
	}
	if b&2 != 0 {
		out = append(out, n+1)
	}
	if b&4 != 0 {
		out = append(out, n-3)
	}
	if b&8 != 0 {
		out = append(out, n*2)
	}
	if b&16 != 0 {
		out = append(out, -n)
	}
	if b&32 != 0 {
		out = append(out, n+4)
	}
	if b&64 != 0 {
		out = append(out, 5)
	}
	if b&128 != 0 {
		out = append(out, 6)
	}
	x.with(out).sort()
	if len(x.xs) == 0 {
		return -1
	}
	return x.xs[0]*10 + len(x.xs)
}
