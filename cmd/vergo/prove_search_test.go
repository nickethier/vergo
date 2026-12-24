package main

import "testing"

const searchSource = `package pay

import "strings"

func HasNewline(s string) bool { return strings.Contains(s, "\n") }
func Lines(s string) int       { return strings.Count(s, "\n") }
func Key(s string) string      { k, _, _ := strings.Cut(s, "="); return k }
`

const searchTests = `package pay

import "strings"

func RuleLines(s string) bool      { return Lines(s) >= 0 && Lines(s) <= len(s) }
func RuleNoLines(s string) bool    { return HasNewline(s) == (Lines(s) > 0) }
func RuleKeyClean(s string) bool   { return !strings.Contains(Key(s), "=") }
func RuleKeyLength(s string) bool  { return len(Key(s)) <= len(s) }
func RuleKeyAgain(s string) bool   { return Key(Key(s)) == Key(s) }
func RuleIndexByte(s string) bool  { return HasNewline(s) == (strings.IndexByte(s, '\n') >= 0) }
func RuleCutLengths(s string) bool {
	a, b, ok := strings.Cut(s, "=")
	return !ok || len(a)+len(b)+1 == len(s)
}

func RuleFalseLines(s string) bool     { return Lines(s) < len(s) }
func RuleFalseFirst(s string) bool     { return strings.Index(s, "=") <= strings.Index(s, ",") }
`

func TestSearchRules(t *testing.T) {
	proveRules(t, searchSource, searchTests, 9)
}
