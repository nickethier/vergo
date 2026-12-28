// Package packets reads and writes binary messages.
package packets

import (
	"bytes"
	"encoding/binary"
	"errors"
	"io"
)

var ErrShort = errors.New("the message is too short")

// readSize reads four bytes from any reader.
func readSize(r io.Reader) (uint32, error) {
	var b [4]byte
	if _, err := io.ReadFull(r, b[:]); err != nil {
		return 0, ErrShort
	}
	return binary.BigEndian.Uint32(b[:]), nil
}

// Size returns the first four bytes as a number, and how many bytes follow.
func Size(data []byte) (uint32, int, error) {
	r := bytes.NewReader(data)
	n, err := readSize(r)
	return n, r.Len(), err
}

// Head returns at most n bytes from the start.
func Head(data []byte, n uint8) ([]byte, error) {
	return io.ReadAll(io.LimitReader(bytes.NewReader(data), int64(n)))
}

type Point struct {
	X uint16
	Y int8
}

// Read reads a point.
func Read(data []byte) (Point, error) {
	var p Point
	err := binary.Read(bytes.NewReader(data), binary.LittleEndian, &p)
	return p, err
}

// Cursor hands out parts of a message and keeps its first error.
type Cursor struct {
	data []byte
	pos  int
	Err  error
}

func (c *Cursor) take(n int) []byte {
	if c.Err != nil || n > len(c.data)-c.pos {
		c.Err = ErrShort
		return nil
	}
	b := c.data[c.pos : c.pos+n]
	c.pos += n
	return b
}

func (c *Cursor) byte() byte {
	b := c.take(1)
	if b == nil {
		return 0
	}
	return b[0]
}

// Sum adds the first two bytes.
func Sum(data []byte) (byte, error) {
	c := &Cursor{data: data}
	a := c.byte()
	b := c.byte()
	return a + b, c.Err
}

// Writer collects a message.
type Writer struct {
	buf   []byte
	Parts int
}

func (w *Writer) add(b ...byte) { w.buf = append(w.buf, b...); w.Parts++ }

func (w *Writer) part(b []byte) {
	w.add(byte(len(b)))
	w.add(b...)
}

// Join writes both texts, each with its length before it.
func Join(a, b []byte) []byte {
	w := &Writer{}
	w.part(a)
	w.part(b)
	return w.buf
}

// swap changes memory of the caller.
func swap(b []byte) {
	for i, j := 0, len(b)-1; i < j; i, j = i+1, j-1 {
		b[i], b[j] = b[j], b[i]
	}
}

// Swapped returns the bytes in the other order.
func Swapped(data []byte) []byte {
	b := make([]byte, len(data))
	copy(b, data)
	swap(b)
	return b
}

// Records reads numbers until the message ends.
func Records(data []byte) ([]uint16, error) {
	r := bytes.NewReader(data)
	var out []uint16
	for r.Len() > 0 {
		var n uint16
		if err := binary.Read(r, binary.BigEndian, &n); err != nil {
			return nil, ErrShort
		}
		out = append(out, n)
	}
	return out, nil
}
