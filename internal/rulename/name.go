// Package rulename defines the naming convention shared by Vergo and its Action.
package rulename

import (
	"strings"
	"unicode"
	"unicode/utf8"
)

// Match reports whether a Go identifier starts with Rule followed by
// a non-lowercase rune. Callers exclude methods and non-test files.
func Match(name string) bool {
	rest, ok := strings.CutPrefix(name, "Rule")
	first, _ := utf8.DecodeRuneInString(rest)
	return ok && rest != "" && !unicode.IsLower(first)
}
