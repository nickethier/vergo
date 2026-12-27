package main

import "testing"

// Passes that store in one element more than once, or read it back.
const fairSource = `package pay

func Split(total, n int) []int {
	out := make([]int, n)
	for i := range out {
		out[i] = total / n
		if i < total%n {
			out[i]++
		}
	}
	return out
}

func Clamp(xs []int) []int {
	out := make([]int, len(xs))
	for i, x := range xs {
		out[i] = x
		if out[i] < 0 {
			out[i] = 0
		}
		if out[i] > 100 {
			out[i] = 100
		}
	}
	return out
}

type Slot struct{ ID, Left int }

func Slots(n, size int) []Slot {
	out := make([]Slot, n)
	for i := range out {
		out[i].ID = i
		out[i].Left = size
	}
	return out
}
`

const fairTests = `package pay

func RuleSplitFair(total, n, i, j int) bool {
	if total < 0 || n < 1 || i < 0 || j < i || j >= n {
		return true
	}
	s := Split(total, n)
	return s[i] >= s[j] && s[i]-s[j] <= 1
}
func RuleClampInRange(xs []int, i int) bool {
	if i < 0 || i >= len(xs) {
		return true
	}
	y := Clamp(xs)[i]
	return y >= 0 && y <= 100
}
func RuleClampKeeps(xs []int, i int) bool {
	return i < 0 || i >= len(xs) || xs[i] < 0 || xs[i] > 100 || Clamp(xs)[i] == xs[i]
}
func RuleSlots(n, size, i int) bool {
	if n < 0 || i < 0 || i >= n {
		return true
	}
	s := Slots(n, size)
	return s[i].ID == i && s[i].Left == size
}

// Wrong for one share in a group of 7919.
func RuleFalseSplitShare(total, n, i int) bool {
	if total < 0 || n != 7919 || i < 0 || i >= n {
		return true
	}
	x := Split(total, n)[i]
	return x == total/n || x == total/n+1 && i != 6543
}

// Wrong for 101.
func RuleFalseClamp(xs []int, i int) bool {
	return i < 0 || i >= len(xs) || xs[i] < 0 || xs[i] > 101 || Clamp(xs)[i] == xs[i]
}
`

func TestStoreTwiceRules(t *testing.T) {
	proveRules(t, fairSource, fairTests, 6)
}

// Loops with a constant number of passes, which a proof follows one by one.
const passesSource = `package pay

func Labeled(x int) int {
	n := 0
outer:
	for i := 0; i < 4; i++ {
		for j := 0; j < 4; j++ {
			if j == 2 {
				continue outer
			}
			if i == 3 {
				break outer
			}
			n += x
		}
	}
	return n
}

func Weeks(x int) int {
	n := 0
	for w := 0; w < 3; w++ {
		for d := 0; d < 3; d++ {
			if d == w {
				continue
			}
			n += x
		}
	}
	return n
}

func Tiers(x int) int {
	n := 0
	for i := 0; i < 5; i++ {
		if x > i*10 {
			n += 2
		}
	}
	return n
}

func Runes(x int) int {
	n := 0
	for i, r := range "a\xffé!" {
		n += i*1000 + int(r)
	}
	return n + x
}

func Table(k int) int {
	out := make([]int, 4)
	for i := 0; i < 4; i++ {
		out[i] = k * i
	}
	return out[3] - out[1]
}
`

const passesTests = `package pay

func RuleLabeled(x int) bool      { return Labeled(x) == 6*x }
func RuleLabeledValue(x int) bool { return x != 1237 || Labeled(x) == 7422 }
func RuleWeeks(x int) bool        { return Weeks(x) == 6*x }
func RuleTiersEven(x int) bool    { return Tiers(x)%2 == 0 && Tiers(x) <= 10 }
func RuleTiersTop(x int) bool     { return x <= 40 || Tiers(x) == 10 }
func RuleRunes(x int) bool        { return Runes(x) == x+97+65533+233+33+7000 }
func RuleTable(k int) bool        { return Table(k) == 2*k }

// Each of these is wrong for few inputs.
func RuleFalseLabeled(x int) bool { return x != 12963 || Labeled(x) < 77778 }
func RuleFalseTiers(x int) bool   { return Tiers(x) != 8 || x != 37 }
func RuleFalseRunes(x int) bool   { return Runes(x) != 0 || x >= 0 }
`

func TestConstantLoopRules(t *testing.T) {
	proveRules(t, passesSource, passesTests, 10)
}
