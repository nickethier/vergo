package shop

import (
	"bytes"
	"encoding/binary"
	"errors"
	"fmt"
	"io"
)

// ErrCutOff says that a scanned label ends too early.
var ErrCutOff = errors.New("the label is cut off")

// labelReader reads a scanned label and keeps its first error.
type labelReader struct {
	in  io.ByteReader
	err error
}

func newLabelReader(in io.ByteReader) *labelReader { return &labelReader{in: in} }

func (r *labelReader) next() byte {
	if r.err != nil {
		return 0
	}
	b, err := r.in.ReadByte()
	if err != nil {
		r.err = ErrCutOff
		return 0
	}
	return b
}

// Label is what a parcel carries: a service, a flag and a zone.
type Label struct {
	Service byte
	Fragile bool
	Zone    uint16
}

// ScanLabel reads the four bytes of a label.
func ScanLabel(data []byte) (Label, error) {
	r := newLabelReader(bytes.NewReader(data))
	l := Label{Service: r.next(), Fragile: r.next() != 0}
	hi := r.next()
	lo := r.next()
	l.Zone = uint16(hi)<<8 | uint16(lo)
	return l, r.err
}

// PrintLabel writes a label as ScanLabel reads it.
func PrintLabel(l Label) []byte {
	fragile := byte(0)
	if l.Fragile {
		fragile = 1
	}
	return []byte{l.Service, fragile, byte(l.Zone >> 8), byte(l.Zone)}
}

// readService accepts any reader that can give one byte.
func readService(r io.Reader) (byte, error) {
	br, ok := r.(io.ByteReader)
	if !ok {
		return 0, errors.New("the scanner reads only whole labels")
	}
	return br.ReadByte()
}

// ServiceOf returns the first byte of a label, or 0.
func ServiceOf(data []byte) byte {
	b, err := readService(bytes.NewReader(data))
	if err != nil {
		return 0
	}
	return b
}

// ParcelWeight reads the weight, which takes up to ten bytes.
func ParcelWeight(data []byte) (uint64, error) {
	return binary.ReadUvarint(bytes.NewReader(data))
}

type note struct{ in *bytes.Reader }

func (n *note) split() (byte, []byte, error) {
	kind, err := n.in.ReadByte()
	if err != nil {
		return 0, nil, ErrCutOff
	}
	text, err := io.ReadAll(n.in)
	return kind, text, err
}

// SplitNote returns the kind of a note and its text.
func SplitNote(data []byte) (byte, []byte, error) {
	n := &note{in: bytes.NewReader(data)}
	return n.split()
}

// FieldByte encodes one value of a label. It names the type that it cannot use.
func FieldByte(v any) (byte, error) {
	switch v := v.(type) {
	case bool:
		if v {
			return 1, nil
		}
		return 0, nil
	case byte:
		return v, nil
	}
	return 0, fmt.Errorf("a label has no place for a %T", v)
}

func labelError(format string, args ...any) error {
	return fmt.Errorf("%w: %s", ErrCutOff, fmt.Sprintf(format, args...))
}

// CheckLabel says how many bytes are missing.
func CheckLabel(data []byte) error {
	if len(data) < 4 {
		return labelError("%d of %d bytes", len(data), 4)
	}
	return nil
}
