package texts

import "strings"

// Unknown can get a text of any length.
func Unknown(s, text string) bool { return strings.Contains(s, text) }

// Replaced builds a new string.
func Replaced(s string) string { return strings.ReplaceAll(s, "ab", "c") }

// Rune searches for a character instead of a text.
func Rune(s string) bool { return strings.ContainsRune(s, 'é') }
