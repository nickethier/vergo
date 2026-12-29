package shop

import (
	"encoding/binary"
	"errors"
)

// A label printer takes one buffer for all tags of a crate. Each function writes
// a field at an offset and returns where the next one starts.

var ErrTagRoom = errors.New("no room for the tag")

func PutShelf(shelf uint16, buf []byte, off int) (int, error) {
	if off+2 > len(buf) {
		return len(buf), ErrTagRoom
	}
	binary.BigEndian.PutUint16(buf[off:], shelf)
	return off + 2, nil
}

func ReadShelf(buf []byte, off int) (uint16, int, error) {
	if off+2 > len(buf) {
		return 0, len(buf), ErrTagRoom
	}
	return binary.BigEndian.Uint16(buf[off:]), off + 2, nil
}

// PutBarcode writes a barcode, which has 24 bits.
func PutBarcode(code uint32, buf []byte, off int) (int, error) {
	if off+3 > len(buf) {
		return len(buf), ErrTagRoom
	}
	buf[off] = byte(code >> 16)
	buf[off+1] = byte(code >> 8)
	buf[off+2] = byte(code)
	return off + 3, nil
}

func ReadBarcode(buf []byte, off int) (uint32, int, error) {
	if off+3 > len(buf) {
		return 0, len(buf), ErrTagRoom
	}
	return uint32(buf[off])<<16 | uint32(buf[off+1])<<8 | uint32(buf[off+2]), off + 3, nil
}

// PutTag writes a shelf and a barcode, one after the other.
func PutTag(shelf uint16, code uint32, buf []byte, off int) (int, error) {
	off, err := PutShelf(shelf, buf, off)
	if err != nil {
		return off, err
	}
	return PutBarcode(code, buf, off)
}
