package searches

import "strings"

// Longer needs the search for a string of two bytes, which has loops of its own.
func Longer(s string) bool { return strings.Contains(s, "ab") }

// Unknown can get a separator of any length.
func Unknown(s, sep string) bool { return strings.Contains(s, sep) }

// Wide searches for a character of two bytes.
func Wide(s string) bool { return strings.ContainsRune(s, 'é') }

// Final searches from the end, which Go does in a loop.
func Final(s string) int { return strings.LastIndex(s, ".") }
