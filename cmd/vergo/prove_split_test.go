package main

import (
	"testing"

	"github.com/nickethier/vergo/internal/core"
)

const splitSource = `package pay

import (
	"errors"
	"strings"
)

type Address struct{ User, Host string }

var errAddress = errors.New("bad address")

func ParseAddress(s string) (Address, error) {
	parts := strings.Split(s, "@")
	if len(parts) != 2 {
		return Address{}, errAddress
	}
	if parts[0] == "" || parts[1] == "" {
		return Address{}, errors.New("empty part")
	}
	return Address{User: parts[0], Host: parts[1]}, nil
}

func AllFilled(s string) bool {
	for _, p := range strings.Split(s, ",") {
		if p == "" {
			return false
		}
	}
	return true
}

func Last(path string) string {
	parts := strings.Split(path, "/")
	return parts[len(parts)-1]
}

func Version(s string) (string, string, string, bool) {
	p := strings.SplitN(s, ".", 3)
	if len(p) < 3 {
		return "", "", "", false
	}
	return p[0], p[1], p[2], true
}

func Four(s string) bool {
	return len(strings.Split(s, ".")) == 4
}

func Key(s string) string {
	parts := strings.Split(s, ":")
	if len(parts) < 2 {
		return s
	}
	return parts[0]
}

func Longest(s string) int {
	n := 0
	for _, p := range strings.Split(s, " ") {
		if len(p) > n {
			n = len(p)
		}
	}
	return n
}

func Pair(s string) (a, b string, ok bool) {
	parts := strings.Split(s, "/")
	if len(parts) != 2 || parts[0] == "" || parts[1] == "" {
		return "", "", false
	}
	return parts[0], parts[1], true
}

func Setting(line string) (key, value string, ok bool) {
	parts := strings.SplitN(line, "=", 2)
	if len(parts) != 2 {
		return "", "", false
	}
	return parts[0], parts[1], true
}
`

// The rules that people write about a parser: what it accepts, that its parts
// give back the input, and that parsing undoes joining.
const splitTests = `package pay

import "strings"

func RuleAddressJoins(s string) bool {
	a, err := ParseAddress(s)
	return err != nil || a.User+"@"+a.Host == s
}

func RuleAddressFilled(s string) bool {
	a, err := ParseAddress(s)
	return err != nil || a.User != "" && a.Host != ""
}

func RuleAddressNeedsAt(s string) bool {
	_, err := ParseAddress(s)
	return strings.Contains(s, "@") || err != nil
}

func RuleAllFilledNotEmpty(s string) bool { return !AllFilled(s) || s != "" }

func RuleLastShorter(s string) bool       { return len(Last(s)) <= len(s) }

func RuleLastClean(s string) bool         { return !strings.Contains(Last(s), "/") }

func RuleVersionJoins(s string) bool {
	a, b, c, ok := Version(s)
	return !ok || a+"."+b+"."+c == s
}

func RuleFourDots(s string) bool { return Four(s) == (strings.Count(s, ".") == 3) }

func RuleKeyPrefix(s string) bool { return strings.HasPrefix(s, Key(s)) }

func RuleLongestFits(s string) bool { return Longest(s) <= len(s) }

func RuleRoundTrip(a, b string) bool {
	if a == "" || b == "" || strings.Contains(a, "/") || strings.Contains(b, "/") {
		return true
	}
	x, y, ok := Pair(a + "/" + b)
	return ok && x == a && y == b
}

func RuleSettingAccepts(s string) bool {
	_, _, ok := Setting(s)
	return ok == strings.Contains(s, "=")
}

// The last part of a limited split keeps the other separators.
func RuleFalseSettingClean(s string) bool {
	_, v, _ := Setting(s)
	return !strings.Contains(v, "=")
}

func RuleFalsePairJoins(s string) bool {
	a, b, _ := Pair(s)
	return a+"/"+b == s
}
`

func TestSplitRules(t *testing.T) {
	proveRules(t, splitSource, splitTests, 14)
}

// Rules that split strings always assume more than that a length fits an int.
func TestSplitAssumption(t *testing.T) {
	split := core.RenderValue{GoType: "string", Max: "9223372036854775807"}
	list := core.RenderValue{GoType: "[]string", Max: "9223372036854775807", Element: &split}
	want := ruleRestrictions{strings: true}
	var emitted ruleRestrictions
	if want.bound(*list.Element, &emitted) != longestString || want.bound(list, &emitted) != list.Max || emitted != want {
		t.Errorf("%+v %+v", list, split)
	}
	genSplit := &core.Program{Bits: 64, Package: "strings", Function: "genSplit"}
	if !splitsStrings(&core.Program{Bits: 64, Callees: []*core.Program{genSplit}}) || splitsStrings(&core.Program{Bits: 64}) {
		t.Error("wrong rules assume that strings are short")
	}
}
