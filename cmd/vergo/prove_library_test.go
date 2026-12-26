package main

import "testing"

const joinSource = `package pay

import "strings"

func Line(xs []string) string          { return strings.Join(xs, ",") }
func With(xs []string, s string) string { return strings.Join(xs, s) }
func Path(a, b, c string) string       { return strings.Join([]string{a, b, c}, "/") }
func Again(s string) string            { return strings.Join(strings.Split(s, ","), ",") }

// Short says that an int can count the bytes of the joined texts.
func Short(xs []string) bool {
	if len(xs) > 1000 {
		return false
	}
	for _, x := range xs {
		if len(x) > 1000 {
			return false
		}
	}
	return true
}
`

const joinTests = `package pay

import "strings"

func RuleTwo(x, y string) bool { return len(x) > 1000 || len(y) > 1000 || Line([]string{x, y}) == x+","+y }
func RuleOne(x string) bool    { return Line([]string{x}) == x }
func RuleNone(s string) bool   { return With(nil, s) == "" && Line([]string{}) == "" }
func RulePath(a, b, c string) bool {
	return len(a) > 1000 || len(b) > 1000 || len(c) > 1000 || Path(a, b, c) == a+"/"+b+"/"+c
}
func RuleLen(xs []string) bool   { return !Short(xs) || len(Line(xs)) >= len(xs)-1 }
func RuleStart(xs []string) bool { return !Short(xs) || len(xs) == 0 || strings.HasPrefix(Line(xs), xs[0]) }
func RuleEnd(xs []string) bool   { return !Short(xs) || len(xs) == 0 || strings.HasSuffix(Line(xs), xs[len(xs)-1]) }
func RulePiece(xs []string, i int) bool {
	return !Short(xs) || i < 0 || i >= len(xs) || len(xs[i]) <= len(Line(xs))
}
func RuleAgain(s string) bool { return Again(s) == s }

// Go panics if the joined text is too long for an int.
func RuleFalseTwo(x, y string) bool      { return Line([]string{x, y}) == x+","+y }
func RuleFalseTwoShort(x, y string) bool { return len(x) > 1000 || Line([]string{x, y}) == x+","+y }
func RuleFalseLen(xs []string) bool      { return len(Line(xs)) >= len(xs)-1 }

func RuleFalseTwoOther(x, y string) bool { return len(x) > 1000 || len(y) > 1000 || Line([]string{x, y}) == x+";"+y }
func RuleFalseLenMore(xs []string) bool  { return !Short(xs) || len(Line(xs)) >= len(xs) }
func RuleFalseStart(xs []string) bool    { return !Short(xs) || len(xs) < 2 || strings.HasPrefix(Line(xs), xs[1]) }
func RuleFalseAgain(s string) bool       { return strings.Join(strings.Split(s, ","), ";") == s }
`

// Vergo proves once what strings.Join returns, and then that the function in the
// model of each rule does the same.
func TestJoinRules(t *testing.T) { proveRules(t, joinSource, joinTests, 16) }
