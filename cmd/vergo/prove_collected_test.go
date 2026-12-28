package main

import "testing"

const collectedSource = `package pay

import (
	"strings"
	"unicode/utf8"
)

var ignored = map[string]bool{"re": true, "fwd": true}

func Parts(s string) []string {
	var parts []string
	start := -1
	for i := 0; i < len(s); i++ {
		if s[i] == ';' {
			if start >= 0 {
				parts = append(parts, s[start:i])
				start = -1
			}
			continue
		}
		if start < 0 {
			start = i
		}
	}
	if start >= 0 {
		parts = append(parts, s[start:])
	}
	return parts
}

func Marks(s string) []string {
	var parts []string
	start := -1
	for i := 0; i < len(s); i++ {
		if s[i] == ' ' {
			if start >= 0 {
				if part := s[start:i]; !ignored[part] {
					parts = append(parts, part)
				}
				start = -1
			}
			continue
		}
		if start < 0 {
			start = i
		}
	}
	if start >= 0 {
		if part := s[start:]; !ignored[part] {
			parts = append(parts, part)
		}
	}
	return parts
}

const dots = "…"

func Clip(s string, limit int) string {
	if limit < len(dots) {
		return ""
	}
	out := strings.ToValidUTF8(s, "")
	for room := limit - len(dots); len(out) > room; {
		_, size := utf8.DecodeLastRuneInString(out)
		out = out[:len(out)-size]
	}
	return out + dots
}

func ClipEither(s string, limit int) string {
	if limit <= 0 {
		return ""
	}
	out := strings.ToValidUTF8(s, "")
	if limit < 10 {
		for len(out) > limit {
			_, size := utf8.DecodeLastRuneInString(out)
			out = out[:len(out)-size]
		}
		return out
	}
	for room := limit - 3; len(out) > room; {
		_, size := utf8.DecodeLastRuneInString(out)
		out = out[:len(out)-size]
	}
	return out
}
`

const collectedTests = `package pay

import "unicode/utf8"

func RuleParts(s string, i int) bool { p := Parts(s); return i < 0 || i >= len(p) || p[i] != "" }
func RuleMarks(s string, i int) bool {
	p := Marks(s)
	return i < 0 || i >= len(p) || p[i] != "" && !ignored[p[i]]
}
func RuleClip(s string, limit int) bool {
	c := Clip(s, limit)
	return utf8.ValidString(c) && (c == "" || len(c) <= limit)
}
func RuleClipEither(s string, limit int) bool {
	c := ClipEither(s, limit)
	return utf8.ValidString(c) && len(c) <= max(limit, 0)
}
func RuleFalseParts(s string, i int) bool { p := Parts(s); return i < 0 || i >= len(p) || len(p[i]) > 1 }
func RuleFalseClip(s string, limit int) bool { return Clip(s, limit) != "" }
`

func TestCollectedRules(t *testing.T) {
	proveRules(t, collectedSource, collectedTests, 6)
}
