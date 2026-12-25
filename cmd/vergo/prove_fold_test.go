package main

import "testing"

const foldSource = `package pay

import "strings"

func Off(v string) bool { return strings.EqualFold(v, "false") || v == "0" }

func Enabled(v string) bool {
	if v == "" {
		return true
	}
	return !strings.EqualFold(v, "FALSE") && !strings.EqualFold(v, "no")
}

type Level int

func Parse(s string) (Level, bool) {
	switch {
	case strings.EqualFold(s, "debug"):
		return 1, true
	case strings.EqualFold(s, "info"):
		return 2, true
	case strings.EqualFold(s, "task-1"):
		return 3, true
	}
	return 0, false
}

func AnyOff(vs []string) bool {
	for _, v := range vs {
		if strings.EqualFold(v, "off") {
			return true
		}
	}
	return false
}
`

const foldTests = `package pay

import "strings"

func RuleExactCase(s string) bool { return s != "False" || Off(s) }
func RuleOffNotEnabled(s string) bool { return !strings.EqualFold(s, "false") || !Enabled(s) }
func RuleOffOrEnabled(s string) bool { return s == "0" || Off(s) != Enabled(s) || strings.EqualFold(s, "no") }
func RuleOffFirst(s string) bool { return !Off(s) || s[0] == 'f' || s[0] == 'F' || s[0] == '0' }
func RuleSameCase(s string) bool { return strings.EqualFold(s, "false") == strings.EqualFold(s, "FaLsE") }
func RuleParse(s string) bool { l, ok := Parse(s); return ok == (l != 0) }
func RuleParseInfo(s string) bool { l, _ := Parse(s); return l != 2 || len(s) == 4 }
func RuleParseInfo2(s string) bool { l, _ := Parse(s); return !strings.EqualFold(s, "INFO") || l == 2 }
func RuleParseK(s string) bool { l, _ := Parse(s); return l != 3 || len(s) >= 6 && len(s) <= 9 }
// The letter ſ is another form of s, and has two bytes.
func RuleFalseLength(s string) bool { return !strings.EqualFold(s, "false") || len(s) == 5 }
func RuleAnyOff(vs []string, i int) bool { return i < 0 || i >= len(vs) || vs[i] != "OFF" || AnyOff(vs) }
func RuleAnyOffEmpty(vs []string) bool { return len(vs) != 0 || !AnyOff(vs) }
func RuleTwo(a, b string) bool { return !strings.EqualFold(a, "yes") || !strings.EqualFold(b, "no") || a != b }
`

// Vergo proves once what strings.EqualFold returns for an ASCII constant, and then
// that the copy of its loops in the model of each rule does the same.
func TestEqualFoldRules(t *testing.T) {
	proveRules(t, foldSource, foldTests, 13)
}
