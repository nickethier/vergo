// Package pieces builds texts in pieces.
package pieces

import (
	"fmt"
	"strings"
)

// Build writes in a loop.
func Build(xs []string) string {
	var b strings.Builder
	for _, x := range xs {
		b.WriteString(x)
		b.WriteByte(';')
	}
	return b.String()
}

// Tag writes characters, a text and a number.
func Tag(name string, n int) string {
	var b strings.Builder
	b.WriteRune('«')
	b.WriteString(name)
	fmt.Fprintf(&b, " %d", n)
	b.WriteRune('»')
	return b.String()
}

func quote(b *strings.Builder, s string) {
	b.WriteByte('"')
	b.WriteString(s)
	b.WriteByte('"')
}

// Pair gives its builder to another function.
func Pair(x, y string) string {
	b := &strings.Builder{}
	quote(b, x)
	b.WriteByte(',')
	quote(b, y)
	return b.String()
}

// The library builds these with a strings.Builder.
func Lower(s string) string   { return strings.ToLower(s) }
func Upper(s string) string   { return strings.ToUpper(s) }
func Join(xs []string) string { return strings.Join(xs, ",") }
func Slug(s string) string    { return strings.ReplaceAll(strings.ToLower(s), " ", "-") }
func Repeat(s string) string  { return strings.Repeat(s, 3) }
func Words(s string) int      { return len(strings.Fields(s)) }
func Squeeze(s string) string { return strings.Join(strings.Fields(s), " ") }

// Runes counts characters.
func Runes(s string) int { return len([]rune(s)) }

// Character writes one character as a text.
func Character(r rune) string { return string(r) }

// Reverse stores in the slice of characters.
func Reverse(s string) string {
	rs := []rune(s)
	for i, j := 0, len(rs)-1; i < j; i, j = i+1, j-1 {
		rs[i], rs[j] = rs[j], rs[i]
	}
	return string(rs)
}
