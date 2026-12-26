package main

import "testing"

const repeatSource = `package pay

import "strings"

func Rep(s string, n int) string { return strings.Repeat(s, n) }
func Stars(n int) string         { return strings.Repeat("*", min(max(n, 0), 5)) }
func Line(n int) string          { return strings.Repeat("-", n) }
func Pad(s string, w int) string { return s + strings.Repeat(" ", w-len(s)) }
func PadLeft(s string, w int) string {
	if len(s) >= w {
		return s
	}
	return strings.Repeat("0", w-len(s)) + s
}
func Mask(s string) string {
	if len(s) <= 4 {
		return strings.Repeat("*", len(s))
	}
	return strings.Repeat("*", len(s)-4) + s[len(s)-4:]
}
`

const repeatTests = `package pay

import "strings"

func RuleLen(s string, n int) bool {
	return n < 0 || n > 100 || len(s) > 100 || len(strings.Repeat(s, n)) == n*len(s)
}
func RuleNone(s string) bool        { return strings.Repeat(s, 0) == "" }
func RuleOnce(s string) bool        { return strings.Repeat(s, 1) == s }
func RuleZero(s string, n int) bool { return n != 0 || Rep(s, n) == "" }
func RuleOne(s string, n int) bool  { return n != 1 || Rep(s, n) == s }
func RuleTwice(s string) bool       { return len(s) > 1000 || Rep(s, 2) == s+s }
func RuleNext(s string, n int) bool {
	return n < 0 || n > 100 || len(s) > 100 || Rep(s, n+1) == s+Rep(s, n)
}
func RuleStart(s string, n int) bool {
	return n < 1 || n > 100 || len(s) > 100 || strings.HasPrefix(Rep(s, n), s)
}
func RuleEnd(s string, n int) bool {
	return n < 1 || n > 100 || len(s) > 100 || strings.HasSuffix(Rep(s, n), s)
}
func RuleByte(s string, n, i int) bool {
	return n < 0 || n > 100 || len(s) > 100 || i < 0 || i >= len(s)*n || s == "" || Rep(s, n)[i] == s[i%len(s)]
}
func RuleNoSpace(s string, n int) bool {
	return n < 0 || n > 100 || len(s) > 100 || strings.Contains(s, " ") || !strings.Contains(Rep(s, n), " ")
}

func RuleStars(n int) bool    { return n < 0 || n > 5 || len(Stars(n)) == n }
func RuleLine(n int) bool     { return n < 0 || !strings.Contains(Line(n), " ") }
func RuleLineLen(n int) bool  { return n < 0 || len(Line(n)) == n }
func RulePadLen(s string, w int) bool   { return len(s) > w || w > 100 || len(Pad(s, w)) == w }
func RulePadStart(s string, w int) bool { return len(s) > w || w > 100 || strings.HasPrefix(Pad(s, w), s) }
func RulePadByte(s string, w, i int) bool {
	return len(s) > w || w > 100 || i < len(s) || i >= w || Pad(s, w)[i] == ' '
}
func RulePadLeft(s string, w int) bool {
	return w > 1000 || len(PadLeft(s, w)) == max(len(s), w) && strings.HasSuffix(PadLeft(s, w), s)
}
func RuleMaskLen(s string) bool         { return len(Mask(s)) == len(s) }
func RuleMaskHides(s string, i int) bool { return i < 0 || i >= len(s)-4 || Mask(s)[i] == '*' }

// Go panics for a negative count, or if an int cannot hold the length.
func RuleFalseNegative(s string, n int) bool { return n > 100 || len(s) > 100 || len(Rep(s, n)) == n*len(s) }
func RuleRepeatNoLimit(s string, n int) bool     { return n < 0 || n > 100 || len(Rep(s, n)) == n*len(s) }
func RuleTwiceNoLimit(s string) bool       { return Rep(s, 2) == s+s }
func RuleFalsePadShort(s string, w int) bool { return w > 100 || len(Pad(s, w)) == w }

func RuleFalseLen(s string, n int) bool {
	return n < 0 || n > 100 || len(s) > 100 || len(Rep(s, n)) == n*len(s)+1
}
func RuleFalseStart(s string, n int) bool {
	return n < 0 || n > 100 || len(s) > 100 || strings.HasPrefix(Rep(s, n), s)
}
func RuleFalseSame(s string, n int) bool   { return n != 2 || len(s) > 100 || Rep(s, n) == s }
func RuleFalseStars(n int) bool            { return n < 0 || n > 6 || len(Stars(n)) == n }
func RuleFalseLine(n int) bool             { return n < 0 || n > 1000 || !strings.Contains(Line(n), "-") }
func RuleFalsePadEnd(s string, w int) bool { return len(s) > w || w > 100 || strings.HasSuffix(Pad(s, w), " ") }
func RuleFalseMaskEnd(s string) bool       { return len(s) < 4 || strings.HasSuffix(Mask(s), s[len(s)-4:]) }
`

// Vergo proves once what strings.Repeat returns, and then that the function in
// the model of each rule does the same, with its switch for common strings.
func TestRepeatRules(t *testing.T) { proveRules(t, repeatSource, repeatTests, 31) }
