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

// Go panics if the joined text is too long for an int. No computer can hold two
// strings for which it is, but a slice can hold one long string many times.
func RuleTwoNoLimit(x, y string) bool      { return Line([]string{x, y}) == x+","+y }
func RuleTwoShortNoLimit(x, y string) bool { return len(x) > 1000 || Line([]string{x, y}) == x+","+y }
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
// int cannot hold their number. No computer can hold such a string.
func RuleLowerByteNoLimit(s string, i int) bool {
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

const replaceSource = `package pay

import "strings"

func Slug(s string) string  { return strings.ReplaceAll(strings.ToLower(s), " ", "-") }
func Dash(s string) string  { return strings.ReplaceAll(s, " ", "-") }
func Strip(s string) string { return strings.ReplaceAll(s, " ", "") }
func Wide(s string) string  { return strings.ReplaceAll(s, "\t", "    ") }
func Html(s string) string {
	return strings.ReplaceAll(strings.ReplaceAll(s, "&", "&amp;"), "<", "&lt;")
}
func With(s, t string) string { return strings.ReplaceAll(s, " ", t) }
func First(s string) string   { return strings.Replace(s, " ", "-", -1) }
`

const replaceTests = `package pay

import "strings"

func RuleDash(s string) bool     { return !strings.Contains(Dash(s), " ") }
func RuleDashLen(s string) bool  { return len(Dash(s)) == len(s) }
func RuleStrip(s string) bool    { return !strings.Contains(Strip(s), " ") }
func RuleStripLen(s string) bool { return len(Strip(s)) <= len(s) }
func RuleWide(s string) bool     { return len(s) > 1000 || !strings.Contains(Wide(s), "\t") }
func RuleWideLen(s string) bool  { return len(s) > 1000 || len(Wide(s)) <= 4*len(s) }
func RuleEscape(s string) bool     { return len(s) > 1000 || !strings.Contains(Html(s), "<") }
func RuleSlug(s string) bool     { return len(s) > 1000 || !strings.Contains(Slug(s), " ") }
func RuleDashByte(s string, i int) bool {
	t := Dash(s)
	return i < 0 || i >= len(t) || t[i] != ' '
}
func RuleDashSame(s string) bool  { return strings.Contains(s, " ") || Dash(s) == s }
func RuleDashTwice(s string) bool { return Dash(Dash(s)) == Dash(s) }
func RuleWith(s, t string) bool {
	return len(s) > 1000 || len(t) > 1000 || strings.Contains(t, " ") || !strings.Contains(With(s, t), " ")
}
func RuleFirst(s string) bool { return len(First(s)) == len(s) }

// Go panics if an int cannot hold the length of the result.
func RuleWideNoLimit(s string) bool { return !strings.Contains(Wide(s), "\t") }

func RuleFalseDash(s string) bool     { return !strings.Contains(Dash(s), "-") }
func RuleFalseDashSame(s string) bool { return Dash(s) == s }
func RuleFalseStripLen(s string) bool { return len(Strip(s)) == len(s) }
func RuleFalseWith(s, t string) bool {
	return len(s) > 1000 || len(t) > 1000 || !strings.Contains(With(s, t), " ")
}
func RuleSlugNoLimit(s string) bool { return !strings.Contains(Slug(s), " ") }
func RuleFalseSlug(s string) bool { return len(s) > 1000 || len(Slug(s)) == len(s) }
func RuleSlugByte(s string, i int) bool {
	if len(s) > 1000 {
		return true
	}
	t := Slug(s)
	return i < 0 || i >= len(t) || t[i] < 'A' || t[i] > 'Z'
}
func RuleFalseSlugByte(s string, i int) bool {
	if len(s) > 1000 {
		return true
	}
	t := Slug(s)
	return i < 0 || i >= len(t) || t[i] < 'a' || t[i] > 'z'
}
func RuleFalseSlugDash(s string, i int) bool {
	if len(s) > 1000 {
		return true
	}
	t := Slug(s)
	return i < 0 || i >= len(t) || t[i] != '-'
}
`

// The same for strings.ReplaceAll, for an old text of one byte.
func TestReplaceRules(t *testing.T) { proveRules(t, replaceSource, replaceTests, 23) }

const directTests = `package pay

import "strings"

func RuleJoin(x, y string) bool {
	return len(x) > 1000 || len(y) > 1000 || len(strings.Join([]string{x, y}, ",")) == len(x)+len(y)+1
}
func RuleJoinInside(x, y string) bool { return len(x) > 1000 || len(y) > 1000 || Path(x, y) == x+"/"+y }
func RuleLower(s string) bool         { return len(s) > 1000 || len(strings.ToLower(s)) <= 4*len(s) }
func RuleReplace(s string) bool       { return !strings.Contains(strings.ReplaceAll(s, " ", "-"), " ") }

func RuleFalseJoin(x, y string) bool {
	return len(x) > 1000 || len(y) > 1000 || len(strings.Join([]string{x, y}, ",")) == len(x)+len(y)
}
func RuleFalseLower(s string) bool { return strings.ToLower(s) == s }
`

// A rule that runs only one loop usually has it in its own model. These functions
// stay separate, so that the proof can recognize them.
func TestDirectLibraryRules(t *testing.T) {
	proveRules(t, "package pay\n\nimport \"strings\"\n\nfunc Path(x, y string) string { return strings.Join([]string{x, y}, \"/\") }\n", directTests, 6)
}

const writerSource = `package pay

import (
	"fmt"
	"strings"
)

func Bullets(items []string) string {
	var b strings.Builder
	for _, item := range items {
		b.WriteString("- ")
		b.WriteString(item)
		b.WriteByte('\n')
	}
	return b.String()
}

func Label(name string, count int) string {
	var b strings.Builder
	b.WriteString(name)
	if count > 0 {
		fmt.Fprintf(&b, " (%d)", count)
	}
	return b.String()
}
`

const writerTests = `package pay

import "strings"

func RuleBulletsStart(items []string) bool {
	return len(items) == 0 || strings.HasPrefix(Bullets(items), "- "+items[0])
}
func RuleBulletsEmpty(items []string) bool { return (Bullets(items) == "") == (len(items) == 0) }
func RuleBulletsEnd(items []string) bool {
	b := Bullets(items)
	return len(items) == 0 || len(b) > 1000 || strings.HasSuffix(b, "\n")
}
func RuleLabelStart(name string, count int) bool { return strings.HasPrefix(Label(name, count), name) }
func RuleLabelOnly(name string) bool             { return Label(name, 0) == name }

func RuleFalseBulletsStart(items []string) bool {
	return len(items) == 0 || strings.HasPrefix(Bullets(items), "-"+items[0])
}
func RuleFalseLabelStart(name string, count int) bool { return strings.HasPrefix(Label(name, count), name+" ") }
`

func TestWriterRules(t *testing.T) { proveRules(t, writerSource, writerTests, 7) }
