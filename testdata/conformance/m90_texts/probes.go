// Package texts looks for fixed texts of two or more bytes in a string.
package texts

import "strings"

func Absolute(s string) bool { return strings.Contains(s, "://") }

// Scheme splits an address at the first separator.
func Scheme(s string) (scheme, rest string, ok bool) { return strings.Cut(s, "://") }

// Breaks counts matches that do not overlap, in a loop of the strings package.
func Breaks(s string) int { return strings.Count(s, "--") }

// At has a text whose start appears again inside it.
func At(s string) int { return strings.Index(s, "abcab") }

// Accented has a text of one character that takes two bytes.
func Accented(s string) bool { return strings.Contains(s, "é") }

// Sentence has a text that is longer than a vector register.
func Sentence(s string) int {
	return strings.Index(s, "a text that is longer than sixty-four bytes needs another algorithm")
}

func head(s, sep string) string {
	h, _, _ := strings.Cut(s, sep)
	return h
}

// Both passes a longer and a shorter text to the same function.
func Both(s string) string { return head(s, "--") + head(s, "-") }

// Items returns a slice of the parts.
func Items(s string) []string { return strings.Split(s, ", ") }

// Fields searches from a loop.
func Fields(s string) int {
	n := 1
	for {
		_, rest, ok := strings.Cut(s, ", ")
		if !ok {
			return n
		}
		s = rest
		n++
	}
}
