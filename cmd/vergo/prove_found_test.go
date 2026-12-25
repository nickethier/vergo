package main

import "testing"

const foundSource = `package pay

import (
	"strings"
	"unicode/utf8"
)

type Item struct {
	Name string
	Size int
}

func Valid(s string) bool { return len(s) < 100 && utf8.ValidString(s) }

func Find(xs []Item, name string) (Item, bool) {
	for _, x := range xs {
		if x.Name == name {
			return x, true
		}
	}
	return Item{}, false
}

func Digits(s string) bool {
	for i := 0; i < len(s); i++ {
		if s[i] < '0' || s[i] > '9' {
			return false
		}
	}
	return true
}

// Wrap ends the first line at a line break, if there is one before the limit.
func Wrap(s string, limit int) (string, string) {
	if limit < 1 || len(s) <= limit {
		return s, ""
	}
	cut := strings.LastIndex(s[:limit], "\n")
	if cut <= 0 {
		cut = limit
	}
	return s[:cut], s[cut:]
}

// Shorten does not cut a character in two.
func Shorten(s string, limit int) (string, string) {
	if limit < 0 || len(s) <= limit {
		return s, ""
	}
	cut := limit
	for cut > 0 && !utf8.RuneStart(s[cut]) {
		cut--
	}
	return s[:cut], s[cut:]
}

func Same(a, b []string) bool {
	if len(a) != len(b) {
		return false
	}
	for i := range a {
		if a[i] != b[i] {
			return false
		}
	}
	return true
}

func Ext(s string) (string, string) {
	i := strings.LastIndex(s, ".")
	if i < 0 {
		return s, ""
	}
	return s[:i], s[i:]
}
`

const foundTests = `package pay

import (
	"strings"
	"unicode/utf8"
)

func RuleValid(s string) bool { return Valid(s) == (utf8.ValidString(s) && len(s) < 100) }
func RuleFindName(xs []Item, name string) bool {
	x, ok := Find(xs, name)
	return !ok || x.Name == name
}
func RuleFindMissing(xs []Item, name string, i int) bool {
	_, ok := Find(xs, name)
	return ok || i < 0 || i >= len(xs) || xs[i].Name != name
}
func RuleDigitsAt(s string, i int) bool {
	return !Digits(s) || i < 0 || i >= len(s) || s[i] >= '0' && s[i] <= '9'
}
func RuleDigitsTail(s string) bool             { return !Digits(s) || s == "" || Digits(s[1:]) }
func RuleWrapFits(s string, limit int) bool    { a, _ := Wrap(s, limit); return limit < 1 || len(a) <= limit }
func RuleWrapJoins(s string, limit int) bool   { a, b := Wrap(s, limit); return a+b == s }
func RuleShortenFits(s string, limit int) bool { a, _ := Shorten(s, limit); return limit < 0 || len(a) <= limit }
func RuleShortenJoins(s string, limit int) bool { a, b := Shorten(s, limit); return a+b == s }
func RuleExtJoins(s string) bool               { a, b := Ext(s); return a+b == s }
func RuleExtDot(s string) bool                 { _, b := Ext(s); return b == "" || b[0] == '.' }

func RuleSameBothWays(a, b []string) bool { return Same(a, b) == Same(b, a) }

func RuleFalseValid(s string) bool { return utf8.ValidString(s) }
func RuleFalseFind(xs []Item, name string) bool {
	x, _ := Find(xs, name)
	return x.Name == name
}
func RuleFalseDigits(s string) bool              { return s == "" || !Digits(s[1:]) || Digits(s) }
func RuleFalseWrap(s string, limit int) bool     { a, _ := Wrap(s, limit); return limit < 1 || !strings.Contains(a, "\n") }
func RuleFalseShorten(s string, limit int) bool  { a, _ := Shorten(s, limit); return limit < 0 || len(s) < limit || len(a) == limit }
func RuleFalseExt(s string) bool                 { a, b := Ext(s); return b+a == s }
`

// These rules use what a search found, and what the elements that it passed
// are not.
func TestFoundRules(t *testing.T) {
	proveRules(t, foundSource, foundTests, 18)
}
