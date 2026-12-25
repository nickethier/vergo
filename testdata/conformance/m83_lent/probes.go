package lent

import (
	"bytes"
	"errors"
	"io"
)

// Cursor reads bytes from the front of a message. Functions here lend it to
// other functions.
type Cursor struct {
	Data []byte
	At   int
}

var errEnd = errors.New("message ends too soon")

// ReadByte makes a Cursor an io.ByteReader.
func (c *Cursor) ReadByte() (byte, error) {
	if c.At < 0 || c.At >= len(c.Data) {
		return 0, errEnd
	}
	c.At++
	return c.Data[c.At-1], nil
}

func (c *Cursor) take() byte { b := c.Data[c.At]; c.At++; return b }

// Skip changes the struct behind its first parameter.
func Skip(c *Cursor, n int) bool {
	if n < 0 || n > left(c) {
		return false
	}
	c.At += n
	return true
}

func left(c *Cursor) int { return len(c.Data) - c.At }

// Drain has a loop that calls a method that can panic.
func Drain(c *Cursor) byte {
	var sum byte
	for c.At < len(c.Data) {
		sum += c.take()
	}
	return sum
}

// Payload lends its own struct to two functions.
func Payload(data []byte) (byte, bool) {
	c := Cursor{Data: data}
	if !Skip(&c, 2) {
		return 0, false
	}
	return Drain(&c), left(&c) == 0
}

func pair(c *Cursor) (byte, byte) { return c.take(), c.take() }

// Ends panics if there are fewer than two bytes.
func Ends(data []byte) byte {
	a, b := pair(&Cursor{Data: data})
	return a - b
}

// number reads seven bits from each byte, the lowest first.
func number(r io.ByteReader) (uint64, error) {
	var x uint64
	for shift := uint(0); shift < 21; shift += 7 {
		b, err := r.ReadByte()
		if err != nil {
			return 0, err
		}
		x |= uint64(b&0x7f) << shift
		if b < 0x80 {
			return x, nil
		}
	}
	return 0, errors.New("number is too long")
}

// Number passes a reader from the standard library as an interface.
func Number(data []byte) (uint64, error) { return number(bytes.NewReader(data)) }

// Own does the same with a reader of this package.
func Own(data []byte) (uint64, error) { return number(&Cursor{Data: data, At: 1}) }

// Header is the start of a message.
type Header struct{ Kind, Size uint64 }

func header(r io.ByteReader) (h Header, err error) {
	if h.Kind, err = number(r); err != nil {
		return Header{}, err
	}
	h.Size, err = number(r)
	return h, err
}

// Read passes the interface on, twice.
func Read(data []byte) (Header, error) { return header(bytes.NewReader(data)) }

// Empty calls a function that lends its reader.
func Empty(data []byte) bool {
	h, err := Read(data)
	return err == nil && h.Size == 0
}

// again reads a byte twice.
func again(r io.ByteScanner) byte {
	a := one(r)
	r.UnreadByte()
	return a + one(r)
}

func one(r io.ByteReader) byte { b, _ := r.ReadByte(); return b }

// Again passes a larger interface on as a smaller one.
func Again(data []byte) (byte, int) {
	r := bytes.NewReader(data)
	return again(r), r.Len()
}

// Odd lends the reader in a loop.
func Odd(data []byte) byte {
	r := bytes.NewReader(data)
	var sum byte
	for r.Len() > 0 {
		sum += one(r)
		if r.Len() > 0 {
			one(r)
		}
	}
	return sum
}

// Checked compares the interface with nil, which it never is.
func Checked(data []byte) byte { return checked(bytes.NewReader(data)) }

func checked(r io.ByteReader) byte {
	if r == nil {
		return 99
	}
	return one(r)
}
