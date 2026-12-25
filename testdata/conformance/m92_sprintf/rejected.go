package sprintf

import "fmt"

// Padded has a width.
func Padded(n int) string { return fmt.Sprintf("%02d", n) }

// Quoted escapes characters.
func Quoted(s string) string { return fmt.Sprintf("%q", s) }

// Named calls the String method.
func Named(l Level) string { return fmt.Sprintf("%v", l) }

// Flag writes a Boolean.
func Flag(ok bool) string { return fmt.Sprintf("%v", ok) }

// Mismatch writes "%!d(string=...)".
func Mismatch(s string) string { return fmt.Sprintf("%d", any(s)) }

// Missing writes "%!s(MISSING)".
func Missing(s string) string { return fmt.Sprintf("%s%s", []any{s}...) }

// Chosen gets its format from the caller.
func Chosen(format string, n int) string { return fmt.Sprintf(format, n) }

// Failed writes the message of an error.
func Failed(n int) string {
	_, err := Both(n)
	return fmt.Sprintf("failed: %v", err)
}

type shout int

func (shout) Format(f fmt.State, verb rune) { fmt.Fprint(f, "!") }

// Shouted has a Format method, which every verb calls.
func Shouted(n shout) string { return fmt.Sprintf("%d", n) }
