package main

import "testing"

const validSource = `package pay

import (
	"strings"
	"unicode/utf8"
)

// Label accepts only text.
func Label(name string) (string, bool) {
	if name == "" || !utf8.ValidString(name) {
		return "", false
	}
	return "user-" + name, true
}

func Clean(s string) string { return strings.ToValidUTF8(s, "") }

// Backspace removes the last character.
func Backspace(s string) string {
	_, size := utf8.DecodeLastRuneInString(s)
	return s[:len(s)-size]
}

// Clip shortens text to at most limit bytes.
func Clip(s string, limit int) string {
	for len(s) > limit && s != "" {
		_, size := utf8.DecodeLastRuneInString(s)
		s = s[:len(s)-size]
	}
	return s
}

// Cut shortens text by going back to the start of a character.
func Cut(s string, limit int) string {
	if limit < 0 || limit >= len(s) {
		return s
	}
	for limit > 0 && !utf8.RuneStart(s[limit]) {
		limit--
	}
	return s[:limit]
}

func AllValid(names []string) bool {
	for _, name := range names {
		if !utf8.ValidString(name) {
			return false
		}
	}
	return true
}

// Width is the size of all names, where "<" needs four columns.
func Width(names []string, limit int) (int, bool) {
	if limit < 0 {
		return 0, false
	}
	n := 0
	for _, name := range names {
		if !utf8.ValidString(name) {
			return 0, false
		}
		for _, r := range name {
			size := 1
			if r == '<' {
				size = 4
			}
			if size > limit-n {
				return 0, false
			}
			n += size
		}
	}
	return n, true
}

func EndsWith(s string, r rune) bool {
	last, size := utf8.DecodeLastRuneInString(s)
	return size > 0 && last == r
}
`

const validTests = `package pay

import (
	"strings"
	"unicode/utf8"
)

func RuleLabel(s string) bool { l, ok := Label(s); return !ok || utf8.ValidString(l) && len(l) > 5 }
func RuleTwoParts(a, b string) bool { return !utf8.ValidString(a) || !utf8.ValidString(b) || utf8.ValidString(a + "/" + b) }
func RuleConstants(s string) bool { return s != "Zoë" || utf8.ValidString(s) && !utf8.ValidString("Zo\xeb") && Clean("a\xff\xfeb") == "ab" }
func RuleClean(s string) bool { c := Clean(s); return utf8.ValidString(c) && len(c) <= len(s) }
func RuleCleanSame(s string) bool { return !utf8.ValidString(s) || Clean(s) == s }
func RuleReplacedNoLimit(s string) bool { return utf8.ValidString(strings.ToValidUTF8(s, "\uFFFD")) }
func RuleBackspace(s string) bool { return !utf8.ValidString(s) || utf8.ValidString(Backspace(s)) }
func RuleBackspaceSize(s string) bool { b := Backspace(s); return s == "" && b == "" || len(b) < len(s) && len(b) >= len(s)-4 }
func RuleClip(s string, limit int) bool { c := Clip(s, limit); return c == "" || len(c) <= limit }
func RuleClipValid(s string, limit int) bool { return !utf8.ValidString(s) || utf8.ValidString(Clip(s, limit)) }
func RuleCut(s string, limit int) bool { return !utf8.ValidString(s) || utf8.ValidString(Cut(s, limit)) }
func RuleAllValid(names []string, i int) bool { return i < 0 || i >= len(names) || !AllValid(names) || utf8.ValidString(names[i]) }
func RuleWidth(names []string, limit int) bool { n, ok := Width(names, limit); return !ok || n >= 0 && n <= limit }
func RuleLastError(s string) bool { return !utf8.ValidString(s) || !EndsWith(s, utf8.RuneError) || len(s) >= 3 }
func RuleFalseSlice(s string) bool { return !utf8.ValidString(s) || len(s) < 3 || utf8.ValidString(s[:3]) }
// The replacement has three bytes.
func RuleFalseReplacedNoLimit(s string) bool { return len(strings.ToValidUTF8(s, "\uFFFD")) <= len(s) }
func RuleFalseLastSize(s string) bool { _, n := utf8.DecodeLastRuneInString(s); return !utf8.ValidString(s) || n <= 1 }
func RuleFalseParts(a, b string) bool { return !utf8.ValidString(a + b) || utf8.ValidString(a) }
func RuleFalseReplacement(r string) bool { return len(r) > 9 || utf8.ValidString(strings.ToValidUTF8("a\xff", r)) }
`

// Vergo proves once what the functions for UTF-8 return, and then that the copies
// of their loops in the model of each rule do the same.
func TestValidRules(t *testing.T) {
	proveRules(t, validSource, validTests, 19)
}
