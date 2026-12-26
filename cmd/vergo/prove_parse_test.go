package main

import "testing"

// strconv.Atoi has a loop for short numbers and one for all others, and each of
// them has many ways through a pass. These rules need nothing from them except
// that they end.
const parseSource = `package pay

import (
	"errors"
	"strconv"
)

func ParsePort(text string) (uint16, error) {
	n, err := strconv.Atoi(text)
	if err != nil {
		return 0, err
	}
	if n < 1 || n > 65535 {
		return 0, errors.New("port out of range")
	}
	return uint16(n), nil
}

func PageSize(text string) int {
	n, err := strconv.Atoi(text)
	if err != nil || n < 1 {
		return 20
	}
	return min(n, 100)
}

func Discount(text string) (int64, error) {
	n, err := strconv.ParseInt(text, 10, 64)
	if err != nil {
		return 0, err
	}
	return max(0, min(n, 100)), nil
}
`

const parseTests = `package pay

func RulePort(text string) bool     { p, err := ParsePort(text); return err != nil || p >= 1 }
func RulePageSize(text string) bool { n := PageSize(text); return n >= 1 && n <= 100 }
func RuleDiscount(text string) bool { n, _ := Discount(text); return n >= 0 && n <= 100 }

func RuleFalsePageSize(text string) bool { return PageSize(text) <= 50 }
`

func TestParseRules(t *testing.T) {
	proveRules(t, parseSource, parseTests, 4)
}
