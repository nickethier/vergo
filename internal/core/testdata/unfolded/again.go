package unfolded

import (
	"errors"
	"fmt"
	"strings"
)

type objD struct {
	n, m int
	fl   float64
	next *objD
}

func (o *objD) Error() string { return "objD" }

func pickD(k int, a, b *objD) *objD {
	if k > 2 {
		a.m++
		return a
	}
	b.n += k
	return b
}

func isBigD(k int, a, b *objD) bool {
	k += a.n
	p := pickD(k, a, b)
	p.n++
	return p.n+k > 4
}

var (
	numberD int
	listD   []int
	tableD  map[string]int
)

type tickD []int

func (t tickD) String() string { t[0]++; return fmt.Sprint(t[0]) }

type noisyD struct{ s []int }

func (e noisyD) Error() string   { return "noisy" }
func (e noisyD) Is(_ error) bool { e.s[0] += 10; return false }

func bumpRuneD(r rune) rune { numberD++; return r }

func countUntil(xs []int, stop int, o *objD) int {
	r := 0
	for _, x := range xs {
		if x == stop {
			return 100
		}
		if x == 2 {
			continue
		}
		r++
	}
	o.n = r
	return r
}

// The first run of a loop leaves a region around it.
func ReturnThenContinue(xs []int, stop int) (int, int) {
	o := &objD{n: -1}
	return countUntil(xs, stop, o), o.n
}

func countInSwitch(xs []int, o *objD) int {
	r := 0
	for _, x := range xs {
		switch {
		case x == 1:
			return 100
		case x == 2:
			break
		default:
			r++
		}
	}
	o.n = r
	return r
}

func ReturnThenBreak(xs []int) (int, int) {
	o := &objD{n: -1}
	return countInSwitch(xs, o), o.n
}

func countPairs(xs []int, o *objD) int {
	r := 0
outer:
	for _, x := range xs {
		for _, y := range xs {
			if x > y {
				return 100 + r
			}
			switch {
			case y == 2:
				break
			case x == 3:
				continue outer
			default:
				r++
			}
			r += 2
		}
	}
	o.n = r
	return r
}

func ReturnFromPairs(xs []int) (int, int) {
	o := &objD{n: -1}
	return countPairs(xs, o), o.n
}

// A nil interface is not equal to a nil pointer.
func NilPointerInInterface(n int) (bool, bool, int) {
	var v any
	var p *objD
	return v == p, v != p, n
}

func NilPointerError(n int) (bool, bool, int) {
	var err error
	var p *objD
	if n > 3 {
		err = p
	}
	return err == p, err != nil, n
}

func NilOfParameter(b *strings.Builder, n int) (bool, bool, int) {
	var v any
	return v == b, b != v, n
}

func NilInterfaceSwitch(n int) (string, int) {
	var v any
	var p *objD
	switch v {
	case p:
		return "pointer", n
	case nil:
		return "nil", n
	}
	return "none", n
}

// Go computes float constants without -0.
func MinusZeroConverted(n int) (float64, float32, int) {
	k := 0
	x := float64(k)
	y := float32(k)
	return -x, -y, n
}

func MinusZeroDifference(n int) (float64, int) {
	a, b, c := 0.5, 0.5, -1.0
	x := a - b
	return x * c, n
}

func MinusZeroField(n int) (bool, int) {
	o := &objD{}
	o.fl = float64(o.n)
	x := -o.fl
	return fmt.Sprint(x) == "-0", n
}

// The places on the left are found before the assignments.
func NoPackageList(n int) int {
	old := []int{n, 2}
	listD = old
	listD, listD[0] = []int{7, 8}, 5
	return old[0]*10 + listD[0]
}

func NoPackageMap(n int) int {
	old := map[string]int{"a": n}
	tableD = old
	tableD, tableD["a"] = map[string]int{}, 5
	return old["a"]*100 + tableD["a"]
}

func NoPackageIndex(n int) int {
	numberD = 0
	xs := []int{n, 1, 2}
	numberD, xs[numberD+1] = 1, 50
	return xs[0]*100 + xs[1]*10 + xs[2]
}

// Code of other packages calls code of the module.
func NoStringMethodOrder(n int) int {
	x := []int{n}
	return x[0]*1000 + len(fmt.Sprint(tickD(x)))
}

func NoIsMethodOrder(n int) (int, bool) {
	x := []int{n}
	return x[0] * 2, errors.Is(noisyD{x}, errors.New("a"))
}

func NoCallbackOrder(n int) int {
	numberD = n
	return numberD*1000 + len(strings.Map(bumpRuneD, "abc"))
}

func SplitRightSide(n, k int) (int, int, int) {
	a, b := &objD{n: 1}, &objD{n: 2}
	r := 0
	for i := range 3 {
		if n > i && (isBigD(k, a, b) || pickD(i, b, a) == a) && isBigD(i, b, a) {
			r = r*2 + 1
			continue
		}
		r += pickD(k+i, a, b).n
	}
	return r, a.n*10 + a.m, b.n*10 + b.m
}
