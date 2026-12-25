package lent

import (
	"bytes"
	"io"
)

func both(a, b *Cursor) int { a.At++; b.At++; return a.At }

// Shared gives one struct two names.
func Shared(data []byte) int { c := Cursor{Data: data}; return both(&c, &c) }

// Second lends a struct as another argument than the first.
func Second(data []byte) int { c := Cursor{Data: data}; return move(2, &c) }

func move(n int, c *Cursor) int { c.At += n; return c.At }

var last *Cursor

func keep(c *Cursor) { last = c }

// Kept lends a struct to a function that keeps the pointer.
func Kept(data []byte) int { c := Cursor{Data: data}; keep(&c); return c.At }

func advance(c *Cursor) int { c.At++; return c.At }

// Unordered reads a field next to a call that changes it.
func Unordered(data []byte) int { c := Cursor{Data: data}; return c.At + advance(&c) }

// Mixed passes readers of two types to one function.
func Mixed(data []byte) byte { return one(bytes.NewReader(data)) + one(&Cursor{Data: data}) }

func position(r io.ByteReader) int {
	if c, ok := r.(*Cursor); ok {
		return c.At
	}
	return -1
}

// Asserted takes the pointer out of the interface.
func Asserted(data []byte) int { return position(&Cursor{Data: data}) }

// Open does not know which reader it gets.
func Open(r io.ByteReader) byte { return one(r) }
