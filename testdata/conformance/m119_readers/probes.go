// Package packets decodes and encodes small messages.
package packets

import (
	"bufio"
	"bytes"
	"encoding/binary"
	"errors"
	"fmt"
	"io"
	"strings"
)

var ErrShort = errors.New("short message")

// ReadFlag gets its reader as an interface.
func ReadFlag(r io.ByteReader) (bool, error) {
	b, err := r.ReadByte()
	if err != nil {
		return false, err
	}
	return b != 0, nil
}

func Flag(data []byte) (bool, error) { return ReadFlag(bytes.NewReader(data)) }

// readKind asks for the method that it needs.
func readKind(r io.Reader) (byte, error) {
	br, ok := r.(io.ByteReader)
	if !ok {
		br = bufio.NewReader(r)
	}
	return br.ReadByte()
}

func Kind(data []byte) (byte, bool) {
	b, err := readKind(bytes.NewReader(data))
	return b, err == nil
}

func First(s string) (rune, bool) {
	r, _, err := strings.NewReader(s).ReadRune()
	return r, err == nil
}

// Length reads a number of up to ten bytes.
func Length(data []byte) (uint64, error) { return binary.ReadUvarint(bytes.NewReader(data)) }

// Decoder keeps its first error.
type Decoder struct {
	in   io.ByteReader
	Read int
	Err  error
}

func NewDecoder(r io.ByteReader) *Decoder { return &Decoder{in: r} }

func (d *Decoder) Byte() byte {
	if d.Err != nil {
		return 0
	}
	b, err := d.in.ReadByte()
	if err != nil {
		d.Err = ErrShort
		return 0
	}
	d.Read++
	return b
}

// Pair reads two bytes.
func Pair(data []byte) (uint16, error) {
	d := NewDecoder(bytes.NewReader(data))
	hi := d.Byte()
	lo := d.Byte()
	return uint16(hi)<<8 | uint16(lo), d.Err
}

// Message is a kind and everything after it.
type Message struct{ in *bytes.Reader }

func (m *Message) split() (byte, []byte, error) {
	kind, err := m.in.ReadByte()
	if err != nil {
		return 0, nil, ErrShort
	}
	body, err := io.ReadAll(m.in)
	return kind, body, err
}

func Split(data []byte) (byte, []byte, error) {
	m := &Message{in: bytes.NewReader(data)}
	return m.split()
}

// Encode accepts some types and names the others.
func Encode(v any) (byte, error) {
	switch v := v.(type) {
	case bool:
		if v {
			return 1, nil
		}
		return 0, nil
	case byte:
		return v, nil
	}
	return 0, fmt.Errorf("cannot encode a %T", v)
}

// Show prints a value that can have methods of its own.
func Show(v any) error { return fmt.Errorf("bad value %v", v) }

func failf(format string, args ...any) error {
	return fmt.Errorf("%w: %s", ErrShort, fmt.Sprintf(format, args...))
}

// Check passes a list of arguments on.
func Check(data []byte, want int) error {
	if len(data) < want {
		return failf("%d of %d bytes", len(data), want)
	}
	return nil
}

// Restart makes a new decoder in each pass, which an inner loop then uses.
func Restart(xs []byte) int {
	sum := 0
	for i := range xs {
		d := NewDecoder(bytes.NewReader(xs))
		for range i {
			d.Byte()
		}
		sum += int(d.Byte())
	}
	return sum
}
