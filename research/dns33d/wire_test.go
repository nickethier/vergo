package dnspilot

import (
	"encoding/binary"
	"encoding/hex"
	"fmt"
	"testing"
)

// The pilot speaks a strict subset of RFC 1035, independent of the server's
// codec. Each transaction has one uncompressed question of type A, class IN.
func question(tx int) (string, error) {
	const suffix = "\x04test\x00\x00\x01\x00\x01"
	switch tx {
	case 1:
		return "\x04fail" + suffix, nil
	case 2:
		return "\x05other" + suffix, nil
	default:
		return "", fmt.Errorf("unknown DNS transaction %d", tx)
	}
}

func queryBytes(tx int) ([]byte, error) {
	q, err := question(tx)
	if err != nil {
		return nil, err
	}
	b := make([]byte, 12, 12+len(q))
	binary.BigEndian.PutUint16(b, uint16(tx))
	b[2] = 1 // recursion desired
	b[5] = 1 // QDCOUNT
	return append(b, q...), nil
}

// Both reply codes are valid on the wire for either transaction. Preserve
// the actual decision so the model can catch a misrouted request.
func decodePacket(data []byte) (tx, rcode int, err error) {
	if len(data) < 12 {
		return 0, 0, fmt.Errorf("short DNS header (%d bytes)", len(data))
	}
	tx = int(binary.BigEndian.Uint16(data))
	q, err := question(tx)
	if err != nil {
		return 0, 0, err
	}
	if binary.BigEndian.Uint64(data[4:12]) != 1<<48 { // counts must be 1,0,0,0
		return 0, 0, fmt.Errorf("unexpected DNS section counts %x", data[4:12])
	}
	if string(data[12:]) != q {
		return 0, 0, fmt.Errorf("unexpected question or trailing data for DNS transaction %d", tx)
	}
	switch flags := binary.BigEndian.Uint16(data[2:4]); flags {
	case 0x0100: // RD
		return tx, 0, nil
	case 0x8102, 0x8105: // QR, RD and SERVFAIL or REFUSED
		return tx, int(flags & 15), nil
	default:
		return 0, 0, fmt.Errorf("unexpected DNS flags %#04x", flags)
	}
}

func TestDNSWire(t *testing.T) {
	for _, v := range []struct {
		tx, code int
		wire     string
	}{
		{1, 0, "000101000001000000000000046661696c04746573740000010001"},
		{2, 0, "000201000001000000000000056f7468657204746573740000010001"},
		{1, 2, "000181020001000000000000046661696c04746573740000010001"},
		{1, 5, "000181050001000000000000046661696c04746573740000010001"},
		{2, 2, "000281020001000000000000056f7468657204746573740000010001"},
		{2, 5, "000281050001000000000000056f7468657204746573740000010001"},
	} {
		b, err := hex.DecodeString(v.wire)
		if err != nil {
			t.Fatal(err)
		}
		if v.code == 0 {
			if got, err := queryBytes(v.tx); err != nil || hex.EncodeToString(got) != v.wire {
				t.Fatalf("query %d: got %x, %v", v.tx, got, err)
			}
		}
		if tx, code, err := decodePacket(b); err != nil || tx != v.tx || code != v.code {
			t.Fatalf("decode %x: got %d, %d, %v", b, tx, code, err)
		}

		// No two allowed frames differ by only one bit.
		for i := range b {
			rejectPacket(t, b[:i])
			for bit := byte(1); bit != 0; bit <<= 1 {
				b[i] ^= bit
				rejectPacket(t, b)
				b[i] ^= bit
			}
		}
		rejectPacket(t, append(b, 0))
		b[1] = byte(3 - v.tx) // valid ID with the other question
		rejectPacket(t, b)
	}
	for _, tx := range []int{-1, 0, 3, 65537} {
		if _, err := queryBytes(tx); err == nil {
			t.Fatalf("encoded unknown transaction %d", tx)
		}
	}
}

func rejectPacket(t *testing.T, b []byte) {
	t.Helper()
	if _, _, err := decodePacket(b); err == nil {
		t.Fatalf("accepted malformed DNS packet %x", b)
	}
}
