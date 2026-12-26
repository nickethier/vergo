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

const caseSource = `package pay

import "strings"

func Lower(s string) string { return strings.ToLower(s) }
func Upper(s string) string { return strings.ToUpper(s) }
func ASCII(s string) bool {
	for i := 0; i < len(s); i++ {
		if s[i] >= 128 {
			return false
		}
	}
	return true
}
func Key(s string) string { return "k:" + Lower(s) }
`

const caseTests = `package pay

func RuleLowerLength(s string) bool { return !ASCII(s) || len(Lower(s)) == len(s) }
func RuleUpperLength(s string) bool {
	for i := 0; i < len(s); i++ {
		if s[i] >= 128 {
			return true
		}
	}
	return len(Upper(s)) == len(s)
}
func RuleLowerByte(s string, i int) bool {
	t := Lower(s[:min(len(s), 1000)])
	return i < 0 || i >= len(t) || t[i] < 'A' || t[i] > 'Z'
}
func RuleUpperByte(s string, i int) bool {
	if len(s) > 1000 {
		return true
	}
	t := Upper(s)
	return i < 0 || i >= len(t) || t[i] < 'a' || t[i] > 'z'
}
func RuleLowerNone(s string) bool {
	if len(s) > 1000 {
		return true
	}
	for _, b := range []byte(Lower(s)) {
		if b >= 'A' && b <= 'Z' {
			return false
		}
	}
	return true
}
func RuleLowerSame(s string) bool {
	for i := 0; i < len(s); i++ {
		if s[i] < 'a' || s[i] > 'z' {
			return true
		}
	}
	return Lower(s) == s
}
func RuleLowerTwice(s string) bool { return !ASCII(s) || Lower(Lower(s)) == Lower(s) }
func RuleUpperTwice(s string) bool { return !ASCII(s) || Upper(Upper(s)) == Upper(s) }
func RuleLowerMost(s string) bool  { return len(s) > 1000 || len(Lower(s)) <= 4*len(s) }
func RuleLowerFirst(s string) bool {
	return !ASCII(s) || s == "" || s[0] != 'H' || Lower(s)[0] == 'h'
}
func RuleBoth(s string, i int) bool {
	return !ASCII(s) || i < 0 || i >= len(s) || Upper(Lower(s))[i] == Upper(s)[i]
}
func RuleKeyMost(s string) bool { return len(s) > 1000 || len(Key(s)) <= 4*len(s)+2 }

// strings.Map asks for four bytes more than the string has, and Go panics if an
// int cannot hold their number.
func RuleFalseLong(s string, i int) bool {
	t := Lower(s)
	return i < 0 || i >= len(t) || t[i] < 'A' || t[i] > 'Z'
}

func RuleFalseLength(s string) bool { return len(s) > 1000 || len(Lower(s)) == len(s) }
func RuleFalseSame(s string) bool   { return !ASCII(s) || Lower(s) == s }
func RuleFalseLetter(s string, i int) bool {
	if len(s) > 1000 {
		return true
	}
	t := Lower(s)
	return i < 0 || i >= len(t) || t[i] < 'a' || t[i] > 'z'
}
func RuleFalseUpper(s string) bool { return !ASCII(s) || Upper(s) == Lower(s) }
`

// The same for strings.ToLower and strings.ToUpper, for ASCII and other text.
func TestLowerRules(t *testing.T) { proveRules(t, caseSource, caseTests, 17) }
