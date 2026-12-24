package searches

import "strings"

// Unknown can get a separator of any length.
func Unknown(s, sep string) bool { return strings.Contains(s, sep) }

// Wide searches for a character of two bytes.
func Wide(s string) bool { return strings.ContainsRune(s, 'é') }
