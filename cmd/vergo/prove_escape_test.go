package main

import "testing"

const escapeSource = `package pay

import "net/url"

func Query(s string) string   { return url.QueryEscape(s) }
func Segment(s string) string { return url.PathEscape(s) }
func Link(k, v string) string { return "/find?" + url.QueryEscape(k) + "=" + url.QueryEscape(v) }

func Letters(s string) bool {
	for i := 0; i < len(s); i++ {
		if s[i] < 'a' || s[i] > 'z' {
			return false
		}
	}
	return true
}
`

const escapeTests = `package pay

import "strings"

func RuleQueryAnd(s string) bool     { return len(s) > 1000 || !strings.Contains(Query(s), "&") }
func RuleQuerySpace(s string) bool   { return len(s) > 1000 || !strings.Contains(Query(s), " ") }
func RuleQueryPlus(s string) bool    { return len(s) > 1000 || strings.Contains(s, " ") || !strings.Contains(Query(s), "+") }
func RuleQuerySize(s string) bool    { return len(s) > 1000 || len(Query(s)) >= len(s) && len(Query(s)) <= 3*len(s) }
func RuleQueryNone(s string) bool    { return len(s) > 1000 || (Query(s) == "") == (s == "") }
func RuleQueryFirst(s string) bool   { return len(s) > 1000 || !strings.HasPrefix(Query(s), "&") }
func RuleQueryLetters(s string) bool { return len(s) > 1000 || !Letters(s) || Query(s) == s }
func RuleQueryTwice(s string) bool   { return len(s) > 1000 || !strings.Contains(Query(Segment(s)), "/") }
func RuleSegmentSlash(s string) bool { return len(s) > 1000 || !strings.Contains(Segment(s), "/") }
func RuleSegmentMark(s string) bool  { return len(s) > 1000 || !strings.Contains("x"+Segment(s), "?") }
func RuleSegmentAnd(s string) bool {
	return len(s) > 1000 || strings.Contains(s, "&") == strings.Contains(Segment(s), "&")
}
func RuleLink(k, v string) bool {
	return len(k) > 1000 || len(v) > 1000 || strings.Count(Link(k, v), "=") == 1
}

// An int may not hold three times the length of a longer string.
func RuleQueryAndNoLimit(s string) bool { return !strings.Contains(Query(s), "&") }

func RuleFalseSegmentAnd(s string) bool { return len(s) > 1000 || !strings.Contains(Segment(s), "&") }
func RuleFalseQueryPlus(s string) bool  { return len(s) > 1000 || !strings.Contains(Query(s), "+") }
func RuleFalseQuerySame(s string) bool  { return len(s) > 1000 || Query(s) == s }
func RuleFalseQuerySize(s string) bool  { return len(s) > 1000 || len(Query(s)) <= 3*len(s)-1 || s == "" }
func RuleFalseQueryPercent(s string) bool {
	return len(s) > 1000 || Query(s) != "%41" && Query(s) != "%25"
}
`

// Vergo proves once what net/url's escape returns, and then that the function in
// the model of each rule does the same.
func TestEscapeRules(t *testing.T) { proveRules(t, escapeSource, escapeTests, 18) }
