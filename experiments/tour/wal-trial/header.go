// Package waltrial is a short write-ahead log header used only to decide
// whether the tour's second example can be a proved header round trip.
package waltrial

import "encoding/binary"

// HeaderSize is the fixed record header: a big-endian length and a kind byte.
const HeaderSize = 5

// Header is one decoded log-record header.
type Header struct {
	Length uint32
	Kind   byte
}

// EncodeHeader writes length and kind into a new header.
func EncodeHeader(length uint32, kind byte) []byte {
	b := make([]byte, HeaderSize)
	binary.BigEndian.PutUint32(b[:4], length)
	b[4] = kind
	return b
}

// DecodeHeader reads a header. ok is false when b is shorter than HeaderSize.
func DecodeHeader(b []byte) (h Header, ok bool) {
	if len(b) < HeaderSize {
		return Header{}, false
	}
	return Header{Length: binary.BigEndian.Uint32(b[:4]), Kind: b[4]}, true
}
