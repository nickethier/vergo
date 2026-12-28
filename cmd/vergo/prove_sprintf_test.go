package main

import "testing"

const sprintfSource = `package pay

import "fmt"

func Key(tenant, name string) string        { return fmt.Sprintf("%s:%s", tenant, name) }
func Label(id int) string                   { return fmt.Sprintf("order-%d", id) }
func Page(path string, n uint16) string     { return fmt.Sprintf("%s?page=%d", path, n) }
`

const paddedSource = `package pay

import "fmt"

func Date(y, m, d int) string        { return fmt.Sprintf("%04d-%02d-%02d", y, m, d) }
func Number(n uint8) string          { return fmt.Sprintf("%03d", n) }
func Cell(n int) string              { return fmt.Sprintf("|%6d|%-4d|", n, n) }
func Id(kind string, n int) string   { return fmt.Sprintf("%s-%06d", kind, n) }
`

const paddedTests = `package pay

import "strings"

func RuleDateLength(y, m, d int) bool          { return len(Date(y, m, d)) >= 10 }
func RuleNumberLength(n uint8) bool            { return len(Number(n)) >= 3 }
func RuleNumberDistinct(a, b uint8) bool       { return a == b || Number(a) != Number(b) }
func RuleCellLength(n int) bool                { return len(Cell(n)) >= 13 }
func RuleIdPrefix(k string, n int) bool        { return strings.HasPrefix(Id(k, n), k+"-") }
func RuleIdDistinct(k string, a, b int) bool   { return a == b || Id(k, a) != Id(k, b) }

func RuleFalseDate(y, m, d int) bool           { return len(Date(y, m, d)) == 10 }
func RuleFalseNumber(n uint8) bool             { return Number(n)[0] == '0' }
`

func TestPaddedRules(t *testing.T) {
	proveRules(t, paddedSource, paddedTests, 8)
}

const sprintfTests = `package pay

import "strings"

func RuleKeyPrefix(t, n string) bool        { return strings.HasPrefix(Key(t, n), t+":") }
func RuleKeyNotEmpty(t, n string) bool      { return Key(t, n) != "" }
func RuleKeySameTenant(t, a, b string) bool { return a == b || Key(t, a) != Key(t, b) }
func RuleKeyHasColon(t, n string) bool      { return strings.Contains(Key(t, n), ":") }
func RuleLabelPrefix(id int) bool           { return strings.HasPrefix(Label(id), "order-") }
func RuleLabelLonger(id int) bool           { return len(Label(id)) > 6 }
func RuleLabelDistinct(a, b int) bool       { return a == b || Label(a) != Label(b) }
func RulePageDistinct(p string, a, b uint16) bool { return a == b || Page(p, a) != Page(p, b) }

func RuleFalseLabel(id int) bool            { return len(Label(id)) < 20 }
func RuleFalseKey(a, b, c, d string) bool   { return Key(a, b) != Key(c, d) || a == c && b == d }
`

func TestSprintfRules(t *testing.T) {
	proveRules(t, sprintfSource, sprintfTests, 10)
}
