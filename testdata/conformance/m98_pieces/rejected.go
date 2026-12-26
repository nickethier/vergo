package pieces

import (
	"fmt"
	"io"
	"strings"
)

// Copied panics, because the second builder was copied after a write.
func Copied(s string) string {
	var a strings.Builder
	a.WriteString(s)
	b := a
	b.WriteString(s)
	return b.String()
}

// Two has two names for one builder.
func Two(s string) string {
	var a strings.Builder
	b := &a
	b.WriteString(s)
	return a.String()
}

// Later writes in a function literal.
func Later(xs []string) string {
	var b strings.Builder
	add := func(s string) { b.WriteString(s) }
	for _, x := range xs {
		add(x)
	}
	return b.String()
}

type page struct{ text strings.Builder }

// Add writes to a builder in a struct.
func (p *page) Add(s string) { p.text.WriteString(s) }

// Used needs the number of bytes that a method returns.
func Used(s string) int {
	var b strings.Builder
	n, _ := b.WriteString(s)
	return n
}

func counted(b *strings.Builder, s string) int {
	b.WriteString(s)
	return b.Len()
}

// Result calls a function that writes and has a result.
func Result(s string) int {
	var b strings.Builder
	return counted(&b, s)
}

func both(a, b *strings.Builder) {
	a.WriteByte('a')
	b.WriteByte('b')
}

// Same gives one builder for two parameters.
func Same() string {
	var b strings.Builder
	both(&b, &b)
	return b.String()
}

// Writer uses a builder through an interface.
func Writer(s string) string {
	var b strings.Builder
	var w io.Writer = &b
	fmt.Fprint(w, s)
	return b.String()
}

// Title is deprecated and calls a function that keeps its last character.
func Title(s string) string { return strings.Title(s) }

type name string

// Named converts to a type of its own.
func Named(r rune) name { return name(r) }
