package main

import "testing"

const trimSource = `package pay

import "strings"

func Name(s string) (string, bool) {
	s = strings.TrimSpace(s)
	if s == "" {
		return "", false
	}
	return s, true
}

func On(v string) bool {
	v = strings.TrimSpace(v)
	return strings.EqualFold(v, "true") || v == "1"
}

func Key(line string) string {
	line = strings.TrimSpace(line)
	if line == "" || line[0] == '#' {
		return ""
	}
	return line
}

func Commas(s string) int {
	n := 0
	for i := 0; i < len(s); i++ {
		if s[i] == ',' {
			n++
		}
	}
	return n
}

func AnyBlank(vs []string) bool {
	for _, v := range vs {
		if strings.TrimSpace(v) == "" {
			return true
		}
	}
	return false
}

func AnyOn(vs []string) bool {
	for _, v := range vs {
		if strings.EqualFold(strings.TrimSpace(v), "on") {
			return true
		}
	}
	return false
}
`

const trimTests = `package pay

import "strings"

func RuleNameFilled(s string) bool { n, ok := Name(s); return ok == (n != "") }
func RuleNameShorter(s string) bool { n, _ := Name(s); return len(n) <= len(s) }
func RuleNameStart(s string) bool { n, ok := Name(s); return !ok || n[0] != ' ' }
func RuleNameEnd(s string) bool { n, ok := Name(s); return !ok || n[len(n)-1] != '\n' }
func RuleNameTwice(s string) bool { n, _ := Name(s); m, _ := Name(n); return m == n }
func RuleNameKnown(s string) bool { n, _ := Name(s); return s != " ab\n" || n == "ab" }
func RuleNameClean(s string) bool {
	n, _ := Name(s)
	return s == "" || s[0] <= ' ' || s[0] >= 0x80 || s[len(s)-1] <= ' ' || s[len(s)-1] >= 0x80 || n == s
}
`

const otherTrimTests = `package pay

import "strings"

func RuleOn(v string) bool { return v != " True " || On(v) }
func RuleOnFilled(v string) bool { return !On(v) || v != "" }
func RuleKey(s string) bool { k := Key(s); return k == "" || k[0] != '#' }
func RuleSame(a, b string) bool { return a != b || strings.TrimSpace(a) == strings.TrimSpace(b) }
func RuleCommas(s string) bool { return Commas(strings.TrimSpace(s)) <= len(s) }
func RuleAnyBlank(vs []string, i int) bool { return i < 0 || i >= len(vs) || AnyBlank(vs) || strings.TrimSpace(vs[i]) != "" }
func RuleAnyOn(vs []string, i int) bool { return i < 0 || i >= len(vs) || vs[i] != " ON" || AnyOn(vs) }
// The last byte of the letter à is the same as that of a no-break space.
func RuleFalseLastByte(s string) bool { n, ok := Name(s); return !ok || n[len(n)-1] != 0xa0 }
`

// Vergo proves once what strings.TrimSpace returns, and then that the copy of its
// loops in the model of each rule does the same.
func TestTrimSpaceRules(t *testing.T) {
	proveRules(t, trimSource, trimTests, 7)
}

// A separate test, because all rules together take too long on a busy runner.
func TestOtherTrimSpaceRules(t *testing.T) { proveRules(t, trimSource, otherTrimTests, 8) }
