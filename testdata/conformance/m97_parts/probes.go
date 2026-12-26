// Package parts has structs that hold another struct whose pointer methods change
// it.
package parts

import (
	"bytes"
	"errors"
)

type Cursor struct {
	Data []byte
	At   int
}

var errEnd = errors.New("message ends too soon")

func (c *Cursor) ReadByte() (byte, error) {
	if c.At >= len(c.Data) {
		return 0, errEnd
	}
	c.At++
	return c.Data[c.At-1], nil
}

func (c *Cursor) next() byte { b := c.Data[c.At]; c.At++; return b }
func (c *Cursor) left() int  { return len(c.Data) - c.At }
func (c *Cursor) skip(n int) bool {
	if n < 0 || n > c.left() {
		return false
	}
	c.At += n
	return true
}
func (c *Cursor) pair() (byte, byte)          { return c.next(), c.next() }
func (c *Cursor) rewind()                     { *c = Cursor{Data: c.Data} }
func (c *Cursor) present() bool               { return c != nil }
func (c *Cursor) limit() int                  { return 8 }
func (c Cursor) at() int                      { return c.At }
func skipTwo(c *Cursor) bool                  { return c.skip(2) }
func skipThen(n int, c *Cursor, by byte) byte { c.skip(n); return c.next() + by }

// Decoder counts the bytes that it reads.
type Decoder struct {
	In    Cursor
	Count int
}

// Next reads a byte and counts it only if there was one.
func (d *Decoder) Next() (byte, error) {
	b, err := d.In.ReadByte()
	if err != nil {
		return 0, err
	}
	d.Count++
	return b, nil
}

// Skip counts before the call and changes the count again after it.
func (d *Decoder) Skip(n int) bool {
	d.Count += n
	if !d.In.skip(n) {
		d.Count -= n
		return false
	}
	return true
}

func (d *Decoder) Pair() int {
	a, b := d.In.pair()
	d.Count += 2
	return int(a) - int(b)
}
func (d *Decoder) Rewind()       { d.In.rewind(); d.Count = 0 }
func (d *Decoder) Two() bool     { return skipTwo(&d.In) }
func (d *Decoder) Then() byte    { return skipThen(d.Count, &d.In, d.In.next()) }
func (d *Decoder) Mixed() int    { d.In.At++; at := d.In.at(); return at*10 + d.In.left() }
func (d *Decoder) Present() bool { return d.In.present() }
func (d *Decoder) Limit() int    { return d.In.limit() }

// Sum adds the bytes that are left.
func (d *Decoder) Sum() (sum byte) {
	for d.In.left() > 0 {
		sum += d.In.next()
		d.Count++
	}
	return sum
}

// Frame holds a decoder and gets the methods of its cursor.
type Frame struct {
	Decoder
	Cursor
}

func (f *Frame) read() (byte, byte) {
	a, err := f.Next()
	if err != nil {
		return 0, f.next()
	}
	f.Decoder.In.skip(1)
	return a, f.Cursor.next()
}

// Deep reads through two levels, and from two cursors that must stay apart.
func Deep(data []byte) (byte, byte, int, int) {
	f := Frame{Decoder: Decoder{In: Cursor{Data: data}}, Cursor: Cursor{Data: data, At: 1}}
	a, b := f.read()
	return a, b, f.In.At, f.At
}

// Local calls the methods on parts of its own variables.
func Local(data []byte) (byte, int) {
	d, e := Decoder{In: Cursor{Data: data}}, Decoder{In: Cursor{Data: data}}
	d.In.skip(1)
	x := d.In.next()
	x -= e.In.next()
	return x, d.In.At*10 + e.In.At
}

// Handed gets the cursor of a decoder as an argument twice.
func Handed(data []byte) (byte, int) {
	d := &Decoder{In: Cursor{Data: data}}
	skipTwo(&d.In)
	x := skipThen(1, &d.In, 100)
	return x, d.In.At
}

// Buffer holds a reader from the standard library.
type Buffer struct {
	in  bytes.Reader
	bad bool
}

func (b *Buffer) next() byte {
	x, err := b.in.ReadByte()
	b.bad = b.bad || err != nil
	return x
}

// Number reads two bytes, the lowest first.
func Number(data []byte) (int, bool, int) {
	var b Buffer
	b.in.Reset(data)
	x := int(b.next()) + int(b.next())<<8
	return x, b.bad, b.in.Len()
}

// Again puts the last byte back.
func Again(data []byte) (byte, bool) {
	var b Buffer
	b.in.Reset(data)
	first := b.next()
	if b.in.UnreadByte() != nil {
		return 0, false
	}
	return first - b.next(), true
}
