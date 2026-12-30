package helpers

import "slices"

// These fill a new list with copy, or change the list of a named result.

func Interval(pfx string, key, end []byte) (from, to []byte) {
	from = make([]byte, len(pfx)+len(key))
	copy(from[copy(from, pfx):], key)
	if len(end) == 1 && end[0] == 0 {
		to = make([]byte, len(pfx))
		copy(to, pfx)
		ok := false
		for i := len(to) - 1; i >= 0; i-- {
			if to[i]++; to[i] != 0 {
				ok = true
				break
			}
		}
		if !ok {
			to = []byte{0}
		}
	} else if len(end) >= 1 {
		to = make([]byte, len(pfx)+len(end))
		copy(to[copy(to, pfx):], end)
	}
	return from, to
}

func Join(a, b []int) []int {
	out := make([]int, len(a)+len(b))
	copy(out[copy(out, a):], b)
	return out
}

func JoinSwapped(a, b []int) []int {
	out := make([]int, len(b)+len(a))
	copy(out[copy(out, a):], b)
	return out
}

func JoinSteps(a, b []int) []int {
	out := make([]int, len(a)+len(b))
	copy(out, a)
	copy(out[len(a):], b)
	return out
}

func JoinWrongStep(a, b []int) []int {
	out := make([]int, len(a)+len(b))
	copy(out, a)
	copy(out[len(b):], b)
	return out
}

func JoinWrongSize(a, b []int) []int {
	out := make([]int, len(a)+len(a))
	copy(out[copy(out, a):], b)
	return out
}

func JoinTwice(a, b []int) []int {
	out := make([]int, len(a)+len(b))
	copy(out[copy(out, a):], a)
	return out
}

func JoinOver(a, b []int) []int {
	out := slices.Clone(a)
	out = make([]int, len(out)+len(b))
	copy(out[copy(out, out):], b)
	return out
}

func JoinName(a, b []int) int {
	x := slices.Clone(a)
	y := x
	x = make([]int, len(y)+len(b))
	copy(x[copy(x, y):], b)
	y = append(y, 1)
	if len(x) > 0 {
		x[0] = 7
	}
	return sum(x) + sum(y)
}

func JoinShadow(a, b []int) int {
	n := 0
	{
		a := make([]int, len(a)+len(b))
		copy(a[copy(a, a):], b)
		n = sum(a)
	}
	return n + sum(a)
}

func JoinEmpty(a, b []int) bool {
	out := make([]int, len(a)+len(b))
	copy(out[copy(out, a):], b)
	return out == nil
}

func JoinGrow(a, b []int) int {
	out := make([]int, len(a)+len(b))
	copy(out[copy(out, a):], b)
	x := append(out, 1)
	y := append(out, 2)
	return sum(x) + sum(y) + sum(out)
}

func JoinLoop(a []int) int {
	var all []int
	for range 3 {
		next := make([]int, len(all)+len(a))
		copy(next[copy(next, all):], a)
		all = next
	}
	return sum(all)
}

func SameList(a []int) []int {
	out := make([]int, len(a))
	copy(out, a)
	return out
}

func SameThenSet(a []int) int {
	out := make([]int, len(a))
	copy(out, a)
	for i := range out {
		out[i]++
	}
	return sum(a)*3 + sum(out)
}

func Doubled(a []int) (out []int, n int) {
	out = make([]int, len(a)*2)
	n = copy(out, a)
	n += copy(out[n:], a)
	return
}

func NamedList(a []int, stop bool) (out []int, err error) {
	if stop {
		return
	}
	out = slices.Clone(a)
	bumped(out)
	if len(out) > 2 {
		return
	}
	fill(out, 4)
	return out, nil
}

func NamedDefer(a []int) (out []int) {
	out = slices.Clone(a)
	defer func() { out = out[:len(out)/2] }()
	bumped(out)
	return
}

func NamedSwapped(a []int) (x, y []int) {
	x, y = slices.Clone(a), []int{1, 2}
	bumped(x)
	bumped(y)
	return y, x
}

func NamedBlank(a []int) (out []int, _ int) {
	out = slices.Clone(a)
	bumped(out)
	return
}

func NamedLit(a []int) (out []int) {
	out = slices.Clone(a)
	each := func() { bumped(out) }
	each()
	each()
	return
}
func NamedUse(a []int, stop bool) int {
	x, _ := NamedList(a, stop)
	y, z := NamedSwapped(a)
	return sum(x) + 3*sum(y) + 5*sum(z)
}
func NamedUse2(a []int) int {
	x, _ := NamedBlank(a)
	return sum(x) + sum(NamedLit(a)) + sum(NamedDefer(a))
}
func bumped(xs []int) {
	for i := range xs {
		xs[i]++
	}
}

func OpenGap(x []int, i int) int {
	y := append(slices.Clone(x), 1, 2, 3)
	z := y
	n := copy(y[i+1:], y[i:])
	return sum(y) + 100*n + sum(z)
}

func CloseGap(x []int, i int) int {
	y := append(slices.Clone(x), 1, 2, 3)
	n := copy(y[i:], y[i+1:])
	return sum(y) + 100*n
}

func OpenEmpty(x []int, i int) int {
	y := slices.Clone(x)
	n := copy(y[i+1:], y[i:])
	return sum(y) + 100*n
}

func CloseEmpty(x []int, i int) int {
	y := slices.Clone(x)
	n := copy(y[i:], y[i+1:])
	return sum(y) + 100*n
}

func OpenOther(x []int, i int) int {
	y, z := slices.Clone(x), append(slices.Clone(x), 4)
	copy(y[i+1:], z[i:])
	return sum(y)
}

func OpenOldName(x []int, i int) int {
	y := append(slices.Clone(x), 1, 2, 3)
	z := append(y, 5)
	copy(y[i+1:], y[i:])
	return sum(z)
}

func CloseInLoop(x []int, v int) []int {
	y := append(slices.Clone(x), v)
	for i := 0; i < len(y); {
		if y[i] == v {
			copy(y[i:], y[i+1:])
			y = y[:len(y)-1]
			continue
		}
		i++
	}
	return y
}

func OpenField(x []int, i, v int) int {
	b := box{xs: append(slices.Clone(x), 1, 2)}
	b.xs = append(b.xs, 0)
	copy(b.xs[i+1:], b.xs[i:])
	b.xs[i] = v
	return sum(b.xs)
}
