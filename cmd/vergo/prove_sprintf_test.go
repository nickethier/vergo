package main

import "testing"

const sprintfSource = `package pay

import "fmt"

func Key(tenant, name string) string        { return fmt.Sprintf("%s:%s", tenant, name) }
func Label(id int) string                   { return fmt.Sprintf("order-%d", id) }
func Page(path string, n uint16) string     { return fmt.Sprintf("%s?page=%d", path, n) }
`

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
