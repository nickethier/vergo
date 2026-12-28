package main

import "testing"

const atoiSource = `package pay

import (
	"strconv"
	"strings"
)

func Port(s string) (int, bool) {
	n, err := strconv.Atoi(s)
	if err != nil || n < 1 || n > 65535 {
		return 0, false
	}
	return n, true
}

func Page(s string) int {
	n, err := strconv.Atoi(strings.TrimSpace(s))
	if err != nil || n < 1 {
		return 1
	}
	return n
}

func Limit(s string) (int, error) {
	if s == "" {
		return 50, nil
	}
	n, err := strconv.Atoi(s)
	if err != nil {
		return 0, err
	}
	return min(n, 100), nil
}

func On(v string) bool {
	if v == "" || strings.EqualFold(v, "false") {
		return false
	}
	n, err := strconv.Atoi(v)
	return err != nil || n != 0
}

func Workers(env map[string]string) int {
	if n, err := strconv.Atoi(env["WORKERS"]); err == nil && n > 0 {
		return n
	}
	return 4
}

func Bad(fields []string) int {
	bad := 0
	for _, f := range fields {
		if _, err := strconv.Atoi(f); err != nil {
			bad++
		}
	}
	return bad
}
`

const atoiTests = `package pay

import "strconv"

func RulePortRange(s string) bool { n, ok := Port(s); return ok == (n >= 1 && n <= 65535) }
func RulePortText(n int) bool { m, ok := Port(strconv.Itoa(n)); return n < 1 || n > 65535 || ok && m == n }
func RulePortNone(s string) bool { _, ok := Port(s); return s != "" && s != "0" && s != "-1" && s != "80a" && s != "65536" || !ok }
func RulePage(s string) bool { return Page(s) >= 1 }
func RuleLimit(s string) bool { n, err := Limit(s); return n <= 100 && (err == nil || n == 0) }
func RuleLimitText(n int) bool { m, err := Limit(strconv.Itoa(n)); return err == nil && m <= n }
func RuleLimitConstant(s string) bool { n, err := Limit(s); return s != "+0025" || err == nil && n == 25 }
func RuleRoundTrip(n int) bool { m, err := strconv.Atoi(strconv.Itoa(n)); return err == nil && m == n }
func RuleFirst(s string) bool {
	n, err := strconv.Atoi(s)
	return err != nil || s != "" && (s[0] >= '0' && s[0] <= '9' || s[0] == '+' || s[0] == '-') && (n >= 0 || s[0] == '-')
}
func RuleEach(s string, i int) bool {
	_, err := strconv.Atoi(s)
	return err != nil || i < 1 || i >= len(s) || s[i] >= '0' && s[i] <= '9'
}
`

const otherAtoiTests = `package pay

import "strconv"

func RuleOn(n int) bool { return On(strconv.Itoa(n)) == (n != 0) }
func RuleOff(v string) bool { return v != "" && v != "0" && v != "False" || !On(v) }
func RuleWorkers(env map[string]string) bool { return Workers(env) > 0 && (env["WORKERS"] != "" || Workers(env) == 4) }
func RuleBad(fields []string) bool { return Bad(fields) <= len(fields) }
func RuleBadEmpty(fields []string, i int) bool { return i < 0 || i >= len(fields) || fields[i] != "" || Bad(fields) > 0 }
func RuleWide(n int64) bool { m, err := strconv.ParseInt(strconv.FormatInt(n, 10), 10, 64); return err == nil && m == n }
func RuleWideSame(s string) bool {
	n, err := strconv.Atoi(s)
	m, wide := strconv.ParseInt(s, 10, 64)
	return (err == nil) == (wide == nil) && int64(n) == m
}
// A number can start with zeros or a plus sign.
func RuleFalseText(s string) bool { n, err := strconv.Atoi(s); return err != nil || strconv.Itoa(n) == s }
func RuleFalsePortLength(s string) bool { _, ok := Port(s); return !ok || len(s) <= 5 }
func RuleFalseLimit(s string) bool { n, err := Limit(s); return err != nil || n >= 0 }
// The result of a number that is too large is not 0.
func RuleFalseError(s string) bool { n, err := strconv.Atoi(s); return err == nil || n == 0 }
`

// Vergo proves once what strconv.Atoi and strconv.ParseInt return for any text, and
// then that the copy of their loops in the model of each rule does the same.
func TestAtoiRules(t *testing.T) {
	proveRules(t, atoiSource, atoiTests, 10)
}

// A separate test, because all rules together take too long on a busy runner.
func TestOtherAtoiRules(t *testing.T) { proveRules(t, atoiSource, otherAtoiTests, 11) }
