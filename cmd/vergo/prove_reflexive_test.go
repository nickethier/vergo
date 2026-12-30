package main

import "testing"

// A comparison of a value with itself, also after conversions that change nothing,
// once stopped the check of the model.
func TestReflexiveRules(t *testing.T) {
	proveShopRules(t, `package shop

func Same(n int, m int32, u uint8) bool {
	return (n == n || u == 3) && int64(int(m)) == int64(m) && (uint16(u) == uint16(int(u)) || uint8(n) == uint8(m))
}

func Differs(n int, m int32, on bool) bool {
	if on != on || int(m) != int(m) || int64(m) < int64(m) {
		return n > 3
	}
	return !(n+1 >= n+1 && int(int8(m)) == int(int8(m)))
}
`, `package shop

func RuleSame(n int, m int32, u uint8) bool    { return Same(n, m, u) }
func RuleNeverDiffers(n int, m int32, on bool) bool { return !Differs(n, m, on) }
func RuleFalseSame(n int, m int32) bool { return n == n && int(m) != int(m) }
`, 3, "")
}
