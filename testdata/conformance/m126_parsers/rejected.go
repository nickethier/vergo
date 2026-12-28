package packets

import (
	"bufio"
	"bytes"
	"encoding/binary"
	"io"
)

// Alias keeps a part of the memory that the next read fills.
func Alias(data []byte) (byte, byte) {
	r := bytes.NewReader(data)
	b := make([]byte, 2)
	first := b[:1]
	io.ReadFull(r, b)
	io.ReadFull(r, b)
	return first[0], b[1]
}

// Twice appends to one list through two names.
func Twice(data []byte) ([]byte, []byte) {
	w := &Writer{buf: make([]byte, 0, 4)}
	w.add(data...)
	old := w.buf
	w.add(1)
	old = append(old, 2)
	return old, w.buf
}

// Order reads the position next to a call that moves it. Go leaves open which
// one comes first.
func Order(data []byte) int {
	c := &Cursor{data: data}
	return int(c.byte()) + c.pos
}

// Unknown gets a byte order that only the caller knows.
func Unknown(data []byte, order binary.ByteOrder) (Point, error) {
	var p Point
	err := binary.Read(bytes.NewReader(data), order, &p)
	return p, err
}

// List reads into a list, whose length says how much.
func List(data []byte) ([]uint16, error) {
	out := make([]uint16, 2)
	err := binary.Read(bytes.NewReader(data), binary.BigEndian, out)
	return out, err
}

// Buffered reads through a buffer of its own.
func Buffered(data []byte) (byte, error) { return bufio.NewReader(bytes.NewReader(data)).ReadByte() }

// Stream reads from outside.
func Stream(r io.Reader) (uint32, error) { return readSize(r) }

// Reverse changes memory of its caller.
func Reverse(b []byte) { swap(b) }
