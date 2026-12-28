package packets

import (
	"encoding/binary"
	"strings"
	"testing"
)

// The results that a wrong model would miss.
func TestRejected(t *testing.T) {
	data := []byte{1, 2, 3, 4}
	if a, b := Alias(data); a != 3 || b != 4 {
		t.Error("Alias keeps the first bytes")
	}
	if a, b := Twice([]byte{7}); a[1] != b[1] {
		t.Error("the two lists do not share memory")
	}
	if n := Order(data); n != 1 && n != 2 {
		t.Error("Order counts something else")
	}
	if p, err := Unknown(data, binary.BigEndian); p != (Point{X: 258, Y: 3}) || err != nil {
		t.Error("Unknown reads something else")
	}
	if b, err := Buffered(data); b != 1 || err != nil {
		t.Error("Buffered reads something else")
	}
	if n, err := Stream(strings.NewReader("\x00\x00\x01\x02")); n != 258 || err != nil {
		t.Error("Stream reads something else")
	}
	if n, err := List(data); n[0] != 258 || n[1] != 772 || err != nil {
		t.Error("List reads something else")
	}
	if Reverse(data); data[0] != 4 || data[3] != 1 {
		t.Error("Reverse left the bytes as they were")
	}
}

func TestProbes(t *testing.T) {
	data := []byte{1, 2, 3, 4}
	if b := Swapped(data); b[0] != 4 || data[0] != 1 {
		t.Error("Swapped changed its input, or nothing")
	}
	if n, err := Records(data); len(n) != 2 || n[1] != 772 || err != nil {
		t.Error("wrong numbers")
	}
	if _, err := Records(data[:3]); err != ErrShort {
		t.Error("half a number")
	}
}
