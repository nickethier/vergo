package main

import "testing"

// Each false rule leaves out a condition that a true one has, or says it of the
// wrong function.
const wholeSource = `package pay

import "math"

func Percent(part, whole int) int {
	if whole == 0 {
		return 0
	}
	return int(math.Round(float64(part) / float64(whole) * 100))
}

func Pages(items, size float64) float64 { return math.Ceil(items / size) }
func Down(x float64) float64            { return math.Floor(x) }
func Up(x float64) float64              { return math.Ceil(x) }
func Drop(x float64) float64            { return math.Trunc(x) }
func Near(x float64) float64            { return math.Round(x) }
`

const wholeTests = `package pay

import "math"

func RulePercentInRange(part, whole int) bool {
	if part < 0 || part > whole {
		return true
	}
	p := Percent(part, whole)
	return 0 <= p && p <= 100
}

func RulePercentOfAll(n int) bool { return n <= 0 || Percent(n, n) == 100 }

func RulePercentGrows(a, b, whole int) bool {
	return a < 0 || a > b || b > whole || Percent(a, whole) <= Percent(b, whole)
}

func RuleFalsePercentNeverAll(part, whole int) bool { return part < 0 || part >= whole || Percent(part, whole) < 100 }

func RuleFalsePercentInRange(part, whole int) bool { return part > whole || Percent(part, whole) >= 0 }

func RuleOnePage(items, size float64) bool {
	return !(1 <= items && items <= size && size < 1e300) || Pages(items, size) == 1
}

// The quotient of a tiny and a huge number is 0.
func RuleFalseTinyPage(items, size float64) bool {
	return !(0 < items && items <= size && size < 1e300) || Pages(items, size) == 1
}

func RuleFalseOnePage(items, size float64) bool {
	return !(0 <= items && items <= size && 0 < size && size < 1e300) || Pages(items, size) == 1
}

func RuleBetween(x float64) bool { return math.IsNaN(x) || Down(x) <= x && x <= Up(x) }

func RuleFalseBetween(x float64) bool { return Down(x) <= x && x <= Up(x) }

func RuleNearHalf(x float64) bool { return !(0.5 <= x && x < 1) || Near(x) == 1 }

func RuleFalseNearHalf(x float64) bool { return !(0.4999999999999999 <= x && x < 1) || Near(x) == 1 }

func RuleDropToZero(x float64) bool { return !(-1 < x && x < 1) || Drop(x) == 0 }

func RuleFalseDropToZero(x float64) bool { return !(-1 < x && x < 1) || Down(x) == 0 }

func RuleFalseFloorIsTrunc(x float64) bool { return !(x > -0x1p-1074) || Down(x) == Drop(x) }

func RuleConstantHalves(x int) bool { return Near(2.5) == 3 && Near(-2.5) == -3 && Up(-0.5) == 0 && Down(-0.5) == -1 }
`

func TestWholeNumberRules(t *testing.T) { proveRules(t, wholeSource, wholeTests, 16) }
