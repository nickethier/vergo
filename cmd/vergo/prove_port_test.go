package main

import "testing"

// The number is only a part of the text, and strconv.Atoi has to end for it
// whatever that part is. The false rules fail for one number, so that only the
// model can tell. For them the prover gives up instead of searching for minutes.
const portSource = `package pay

import (
	"errors"
	"fmt"
	"strconv"
	"strings"
)

func ParseHostPort(s string) (string, int, error) {
	h, p, ok := strings.Cut(s, ":")
	if !ok || h == "" {
		return "", 0, errors.New("missing host")
	}
	n, err := strconv.Atoi(p)
	if err != nil || n < 1 || n > 65535 {
		return "", 0, fmt.Errorf("bad port %q", p)
	}
	return h, n, nil
}

func ParseRange(s string) (int, int, error) {
	a, b, ok := strings.Cut(s, "-")
	if !ok {
		return 0, 0, errors.New("missing -")
	}
	low, err := strconv.Atoi(strings.TrimPrefix(a, "+"))
	if err != nil {
		return 0, 0, fmt.Errorf("low: %w", err)
	}
	high, err := strconv.Atoi(b)
	if err != nil {
		return 0, 0, fmt.Errorf("high: %w", err)
	}
	if high < low {
		return 0, 0, fmt.Errorf("%d is less than %d", high, low)
	}
	return low, high, nil
}

func Weight(s string) int {
	i := strings.LastIndexByte(s, '=')
	if i < 0 {
		return 100
	}
	n, err := strconv.Atoi(s[i+1:])
	if err != nil || n < 0 {
		return 0
	}
	return min(n, 100)
}

func PortOr(s string) int {
	_, p, _ := strings.Cut(s, ":")
	n, err := strconv.Atoi(p)
	if err != nil || n < 1 || n > 65536 {
		return 80
	}
	return n
}

func Shard(s string, limits []int) int {
	_, p, _ := strings.Cut(s, ":")
	n, err := strconv.Atoi(p)
	if err != nil || n != 100003 {
		return 0
	}
	return limits[len(limits)]
}
`

const portTests = `package pay

func RulePort(s string) bool  { _, p, err := ParseHostPort(s); return err != nil || p >= 1 && p <= 65535 }
func RuleHost(s string) bool  { h, _, err := ParseHostPort(s); return err != nil || h != "" }
func RuleRange(s string) bool { a, b, err := ParseRange(s); return err != nil || a <= b }
func RuleWeight(s string) bool { w := Weight(s); return w >= 0 && w <= 100 }

func RuleFalseWeight(s string) bool { return Weight(s) != 37 }
func RuleFalsePort(s string) bool              { _, p, err := ParseHostPort(s); return err != nil || p != 40001 }
func RuleFalsePortOr(s string) bool            { p := PortOr(s); return p >= 1 && p <= 65535 }
func RuleFalsePanic(s string, xs []int) bool   { return Shard(s, xs) <= 1 }
`

func TestPortRules(t *testing.T) {
	proveRules(t, portSource, portTests, 8)
}
