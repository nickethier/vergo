package main

import (
	"strings"
	"testing"
)

// url.Parse calls about 40 functions of Go's library, and Vergo does not know the
// answers of three of them.
const addressSource = `package pay

import "net/url"

func HostOf(raw string) string {
	u, err := url.Parse(raw)
	if err != nil {
		return ""
	}
	return u.Host
}

func Home(raw string) string {
	u, err := url.Parse(raw)
	if err != nil || u.Host != "shop.example" {
		return "/"
	}
	return raw
}

func Term(s string) (string, bool) {
	t, err := url.QueryUnescape(s)
	return t, err == nil
}

func Part(s string) (string, bool) {
	t, err := url.PathUnescape(s)
	return t, err == nil
}
`

const addressTests = `package pay

import (
	"net/url"
	"strings"
)

func RuleHomeNoLimit(raw string) bool { to := Home(raw); return to == "/" || to == raw }

func RuleParsedOrFailedNoLimit(raw string) bool {
	u, err := url.Parse(raw)
	return (u == nil) == (err != nil)
}

func RuleConstantHost(n int) bool {
	return HostOf("https://example.com/x") == "example.com" && HostOf("http://a b/") == ""
}

func RuleTermShorterNoLimit(s string) bool { t, _ := Term(s); return len(t) <= len(s) }
func RuleTermErrorNoLimit(s string) bool   { t, ok := Term(s); return ok || t == "" }
func RulePartPlainNoLimit(s string) bool   { t, ok := Part(s); return strings.Contains(s, "%") || ok && t == s }
`

const falseAddressTests = `package pay

import "strings"

func RuleFalseConstantHost(n int) bool { return HostOf("https://example.com/x") == "example.org" }

// False for http://seventeen%25.
func RuleFalsePercent(raw string) bool { return HostOf(raw) != "seventeen%" }

// False with GODEBUG=urlstrictcolons=0.
func RuleFalseSetting(raw string) bool { return HostOf(raw) != "a:1:2" || !strings.HasPrefix(raw, "http:") }

func RuleFalsePartPlain(s string) bool { t, ok := Part(s); return ok && t == s }
func RuleFalseTermPlain(s string) bool { t, ok := Term(s); return strings.Contains(s, "%") || ok && t == s }
`

func TestAddressRules(t *testing.T) { proveRules(t, addressSource, addressTests, 6) }

// A rule with two calls of url.Parse assumes that both get the same answers for
// the same text, see steady_answers.go in internal/core. This is about nothing else.
const twiceSource = addressSource + `
func Mode() string { return os.Getenv("MODE") }

// Both calls are for the same text only if raw has no space at its end.
func Trimmed(raw string) string { return HostOf(strings.TrimSuffix(raw, " ")) }

func Asked(ask func(string) string, raw string) string {
	if HostOf(raw) != "" {
		return ask(raw)
	}
	return ""
}
`

const twiceTests = `package pay

func RuleTwiceNoLimit(raw string) bool { return HostOf(raw) == HostOf(raw) }

func RuleFalseOtherText(raw string) bool { return HostOf(raw) == HostOf(raw + "x") }
func RuleFalseTrimmed(raw string) bool   { return HostOf(raw) == Trimmed(raw) }

// Nothing says that other code gives the same answer twice.
func RuleFalseMode(raw string) bool { return HostOf(raw) != HostOf(raw) || Mode() == Mode() }
func RuleFalseAsked(ask func(string) string, raw string) bool { return Asked(ask, raw) == Asked(ask, raw) }
`

func TestTwoAddressRules(t *testing.T) {
	proveRules(t, strings.Replace(twiceSource, `import "net/url"`, `import ("net/url"; "os"; "strings")`, 1), twiceTests, 5)
}

// The false rules have a test of their own, because every rule about url.Parse
// takes minutes.
func TestFalseAddressRules(t *testing.T) { proveRules(t, addressSource, falseAddressTests, 5) }
