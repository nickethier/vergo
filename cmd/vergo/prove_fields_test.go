package main

import "testing"

const fieldsSource = `package pay

import "strings"

func Words(s string) []string       { return strings.Fields(s) }
func SearchWords(q string) []string { return strings.Fields(strings.ToLower(q)) }
`

const fieldsTests = `package pay

import "strings"

func RuleCount(s string) bool  { return len(Words(s)) <= len(s) }
func RuleNone(s string) bool   { return s != "" || len(Words(s)) == 0 }
func RuleDirect(s string) bool { return len(strings.Fields(s)) <= len(s) }
func RuleNotEmpty(s string) bool {
	for _, f := range Words(s) {
		if f == "" {
			return false
		}
	}
	return true
}
func RuleNoSpace(s string) bool {
	for _, f := range Words(s) {
		if strings.Contains(f, " ") {
			return false
		}
	}
	return true
}
func RuleNoTab(s string) bool {
	for _, f := range Words(s) {
		if strings.Contains(f, "\t") {
			return false
		}
	}
	return true
}
func RuleNoNewline(s string) bool {
	for _, f := range Words(s) {
		if strings.Contains(f, "\n") {
			return false
		}
	}
	return true
}
func RuleShort(s string) bool {
	for _, f := range Words(s) {
		if len(f) > len(s) {
			return false
		}
	}
	return true
}
func RuleBoth(s string) bool {
	for _, w := range strings.Fields(s) {
		if w == "" || strings.Contains(w, " ") {
			return false
		}
	}
	return true
}
func RuleFirst(s string) bool {
	words := Words(s)
	return len(words) == 0 || words[0] != "" && !strings.Contains(words[0], " ")
}
func RulePart(s string, i int) bool {
	words := Words(s)
	return i < 0 || i >= len(words) || words[i] != "" && len(words[i]) <= len(s)
}
func RuleByte(s string, i, j int) bool {
	words := Words(s)
	return i < 0 || i >= len(words) || j < 0 || j >= len(words[i]) || words[i][j] != ' '
}
func RuleSearchWords(q string) bool {
	if len(q) > 1000 {
		return true
	}
	for _, w := range SearchWords(q) {
		if w == "" {
			return false
		}
	}
	return true
}
func RuleSearchCount(q string) bool { return len(q) > 1000 || len(SearchWords(q)) <= 4*len(q) }

// Go panics if an int cannot hold the length of the text in lower case. No
// computer can hold such a text.
func RuleSearchWordsNoLimit(q string) bool {
	for _, w := range SearchWords(q) {
		if w == "" {
			return false
		}
	}
	return true
}

func RuleFalseCount(s string) bool { return len(Words(s)) < len(s) }
func RuleFalseSome(s string) bool  { return s == "" || len(Words(s)) > 0 }
func RuleFalseLong(s string) bool {
	for _, f := range Words(s) {
		if len(f) < 2 {
			return false
		}
	}
	return true
}
func RuleFalseNoComma(s string) bool {
	for _, f := range Words(s) {
		if strings.Contains(f, ",") {
			return false
		}
	}
	return true
}
func RuleFalseShorter(s string) bool {
	for _, f := range Words(s) {
		if len(f) >= len(s) {
			return false
		}
	}
	return true
}
func RuleFalseSearchCount(q string) bool { return len(q) > 1000 || len(SearchWords(q)) < len(q) }
`

// The same as in prove_library_test.go for strings.Fields, for ASCII and other text.
func TestFieldsRules(t *testing.T) { proveRules(t, fieldsSource, fieldsTests, 21) }
