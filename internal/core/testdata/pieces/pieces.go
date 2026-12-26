// Package pieces has functions that build a text piece by piece.
package pieces

import (
	"fmt"
	"strings"
	"unicode"
)

// Lines uses the builder's length, and returns before the end.
func Lines(xs []string) string {
	var b strings.Builder
	for _, x := range xs {
		if x == "" {
			continue
		}
		if b.Len() > 0 {
			b.WriteByte('\n')
		}
		b.WriteString(x)
	}
	if b.Len() == 0 {
		return "none"
	}
	return b.String()
}

// Snake writes a character with one, two or three bytes.
func Snake(s string) string {
	b := &strings.Builder{}
	for i, r := range s {
		if 'A' <= r && r <= 'Z' {
			if i > 0 {
				b.WriteByte('_')
			}
			r += 'a' - 'A'
		}
		b.WriteRune(r)
	}
	return b.String()
}

// Both builds two texts at once, and says that it ignores the results.
func Both(s string, r rune) (string, string, int) {
	var a, b strings.Builder
	_, _ = a.WriteString(s)
	_, _ = b.WriteRune(r)
	_ = a.WriteByte('.')
	_, _ = b.Write([]byte(s))
	_, _ = fmt.Fprintf(&b, "%d", a.Len())
	return a.String(), b.String(), a.Len() - b.Len()
}

// Again uses a text that was read before more was written, and after a reset.
func Again(s string) (string, string, string) {
	var b strings.Builder
	b.WriteString(s)
	first := b.String()
	b.WriteString("!")
	second := b.String()
	b.Reset()
	b.WriteString(first)
	return first, second, b.String()
}

// Grown panics for a negative number.
func Grown(s string, n int) string {
	var b strings.Builder
	b.Grow(n)
	b.WriteString(s)
	return b.String()
}

func field(b *strings.Builder, name string, n int) {
	if n == 0 {
		return
	}
	b.WriteString(name)
	fmt.Fprintf(b, "=%d;", n)
}

// Helped gives the builder to another function.
func Helped(x, y int) string {
	var b strings.Builder
	field(&b, "x", x)
	field(&b, "y", y)
	return b.String()
}

func Join(xs []string, sep string) string { return strings.Join(xs, sep) }
func Lower(s string) string               { return strings.ToLower(s) }
func Upper(s string) string               { return strings.ToUpper(s) }
func Slug(s string) string                { return strings.ReplaceAll(strings.ToLower(s), " ", "-") }
func Replaced(s string) string            { return strings.Replace(s, "ab", "c", 2) }
func Repeated(s string, n int) string     { return strings.Repeat(s, n) }
func Words(s string) []string             { return strings.Fields(s) }
func Squeezed(s string) string            { return strings.Join(strings.Fields(s), " ") }

func Letters(s string) string {
	return strings.Map(func(r rune) rune {
		if unicode.IsLetter(r) {
			return r
		}
		return -1
	}, s)
}

func Runes(s string) []rune    { return []rune(s) }
func Text(runes []rune) string { return string(runes) }
func Character(r rune) string  { return string(r) }
func Letter(b byte) string     { return string(b) }
func Wide(n int64) string      { return string(rune(n)) }

func Reversed(s string) string {
	rs := []rune(s)
	for i, j := 0, len(rs)-1; i < j; i, j = i+1, j-1 {
		rs[i], rs[j] = rs[j], rs[i]
	}
	return string(rs)
}

func Short(s string, n int) string {
	rs := []rune(s)
	if n < 0 || len(rs) <= n {
		return s
	}
	return string(rs[:n]) + "…"
}
