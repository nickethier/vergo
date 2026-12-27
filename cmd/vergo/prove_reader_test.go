package main

import "testing"

const readerSource = `package pay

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
`

const readerTests = `package pay

import "errors"

func RuleLabelNeedsFourBytes(data []byte) bool {
	_, err := ScanLabel(data)
	return (err == nil) == (len(data) >= 4)
}

func RuleLabelCutOff(data []byte) bool {
	_, err := ScanLabel(data)
	return len(data) >= 4 || errors.Is(err, ErrCutOff)
}

func RuleServiceFirst(data []byte) bool { return len(data) == 0 || ServiceOf(data) == data[0] }

func RuleSmallWeight(b byte) bool {
	n, err := ParcelWeight([]byte{b})
	return b >= 128 || err == nil && n == uint64(b)
}

func RuleNoteText(kind, a, b byte) bool {
	k, text, err := SplitNote([]byte{kind, a, b})
	return err == nil && k == kind && len(text) == 2 && text[0] == a && text[1] == b
}

func RuleNoteLength(data []byte) bool {
	_, text, err := SplitNote(data)
	return err != nil || len(text) == len(data)-1
}

func RuleFieldByteKeeps(b byte) bool {
	got, err := FieldByte(b)
	return err == nil && got == b
}

func RuleFieldByteRejects(n int) bool {
	_, err := FieldByte(n)
	return err != nil
}

func RuleCheckLabelAgrees(data []byte) bool {
	return errors.Is(CheckLabel(data), ErrCutOff) == (len(data) < 4)
}
`

func TestReaderRules(t *testing.T) { proveRules(t, readerSource, readerTests, 9) }
