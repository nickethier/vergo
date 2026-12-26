package main

import "testing"

const numberSource = `package pay

import (
	"fmt"
	"strconv"
)

func Label(n int) string { return "order-" + strconv.Itoa(n) }

func Named(n int) string { return fmt.Sprintf("order-%d", n) }

func Key(shop, id int) string { return strconv.Itoa(shop) + ":" + strconv.Itoa(id) }

func Joined(shop, id int) string { return strconv.Itoa(shop) + strconv.Itoa(id) }

func Page(n int64) string {
	if n <= 1 {
		return "/list"
	}
	return "/list?page=" + strconv.FormatInt(n, 10)
}
`

const numberTests = `package pay

import "strings"

func RulePrefix(n int) bool         { return strings.HasPrefix(Label(n), "order-") }
func RuleLonger(n int) bool         { return len(Label(n)) > 6 }
func RuleDistinct(a, b int) bool    { return a == b || Label(a) != Label(b) }
func RulePage(n int64) bool         { return (Page(n) == "/list") == (n <= 1) }
func RuleKey(shop, a, b int) bool   { return a == b || Key(shop, a) != Key(shop, b) }
func RuleNamed(n int) bool          { return Named(n) == Label(n) }
func RuleFalseShort(n int) bool     { return len(Label(n)) < 9 }
func RuleFalseJoined(a, b, c, d int) bool {
	return a == c && b == d || Joined(a, b) != Joined(c, d)
}
`

// The code that strconv.Itoa runs is proved for Go 1.26 and Go 1.27, so run this
// test with both.
func TestNumberTextRules(t *testing.T) {
	proveRules(t, numberSource, numberTests, 8)
}
