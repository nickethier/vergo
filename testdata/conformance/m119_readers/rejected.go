package packets

import (
	"bufio"
	"bytes"
	"errors"
	"fmt"
	"io"
	"os"
)

// Fill reads into memory of the caller.
func Fill(data []byte) (byte, int) {
	var b [2]byte
	n, _ := bytes.NewReader(data).Read(b[:])
	return b[0], n
}

// Exactly does the same through io.ReadFull.
func Exactly(data []byte) ([]byte, error) {
	b := make([]byte, 2)
	_, err := io.ReadFull(bytes.NewReader(data), b)
	return b, err
}

// Shared has two decoders that move one reader.
func Shared(data []byte) byte {
	r := bytes.NewReader(data)
	a, b := NewDecoder(r), NewDecoder(r)
	a.Byte()
	return b.Byte()
}

// Copied has a copy of a decoder. Both move one reader.
func Copied(data []byte) byte {
	a := NewDecoder(bytes.NewReader(data))
	b := *a
	b.Byte()
	return a.Byte()
}

// Kept moves the reader after the decoder got it.
func Kept(data []byte) byte {
	r := bytes.NewReader(data)
	d := NewDecoder(r)
	r.ReadByte()
	return d.Byte()
}

// Either has one of two readers.
func Either(data []byte, whole bool) byte {
	var r io.ByteReader = bytes.NewReader(data)
	if whole {
		r = bufio.NewReader(bytes.NewReader(data))
	}
	b, _ := r.ReadByte()
	return b
}

// File reads from outside of the program.
func File(f *os.File) ([]byte, error) { return io.ReadAll(f) }

var shown int

type loud struct{ n int }

func (l loud) String() string { shown += l.n; return "loud" }

// Loud prints a value whose own method changes a variable.
func Loud() int {
	_ = Show(loud{2})
	return shown
}

// Wrapped asks about an error in a list of arguments.
func Wrapped(args ...any) bool { return errors.Is(fmt.Errorf("bad: %w", args...), ErrShort) }

// TypeName needs the text.
func TypeName(v any) string { return fmt.Sprintf("%T", v) }
