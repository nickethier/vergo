// Package searches looks for one byte in a string with the strings package.
package searches

import "strings"

func Multiline(s string) bool { return strings.Contains(s, "\n") }

func Setting(s string) (key, value string, ok bool) { return strings.Cut(s, "=") }

func Lines(s string) int { return strings.Count(s, "\n") }

// Position takes the byte as an argument.
func Position(s string, c byte) int { return strings.IndexByte(s, c) }

// Base drops a suffix that starts with a dash.
func Base(s string) string {
	if i := strings.Index(s, "-"); i >= 0 {
		return s[:i]
	}
	return s
}

// Dotted passes a character instead of a string.
func Dotted(s string) bool { return strings.ContainsRune(s, '.') }

// Listed searches for a set with one character.
func Listed(s string) int { return strings.IndexAny(s, ",") }

// Both uses the same function for two different separators.
func Both(s string) int { return strings.Index(s, ",") + 100*strings.Index(s, ";") }

// Everywhere searches for the empty string, which is at the start.
func Everywhere(s string) int { return strings.Index(s, "") }

const comma = ","

func field(s, sep string) string {
	head, _, _ := strings.Cut(s, sep)
	return head
}

// First passes the separator through a function of this package.
func First(s string) string { return field(s, comma) }

// Fields searches from a loop.
func Fields(s string) int {
	n := 1
	for {
		i := strings.IndexByte(s, ',')
		if i < 0 {
			return n
		}
		s = s[i+1:]
		n++
	}
}
