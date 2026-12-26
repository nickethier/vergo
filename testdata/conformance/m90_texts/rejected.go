package texts

import "strings"

// Unknown can get a text of any length.
func Unknown(s, text string) bool { return strings.Contains(s, text) }

// Replaced looks for a text that is not a constant.
func Replaced(s, old string) string { return strings.ReplaceAll(s, old, "c") }

// Rune searches for a character instead of a text.
func Rune(s string) bool { return strings.ContainsRune(s, 'é') }
