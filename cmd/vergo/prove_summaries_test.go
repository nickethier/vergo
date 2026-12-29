package main

import "testing"

const ticketSource = `package pay

import (
	"bytes"
	"encoding/binary"
	"errors"
	"io"
)

var (
	errLong  = errors.New("too long")
	errOther = errors.New("not a ticket")
)

type Seat struct {
	Row   uint8
	Place uint8
}

type Ticket struct {
	Kind  uint8
	Name  []byte
	Seats []Seat
}

// readSize reads a number in groups of seven bits.
func readSize(r io.ByteReader) (uint32, error) {
	var n uint32
	for i := 0; i < 3; i++ {
		b, err := r.ReadByte()
		if err != nil {
			return 0, err
		}
		n |= uint32(b&0x7f) << (7 * i)
		if b < 0x80 {
			return n, nil
		}
	}
	return 0, errLong
}

func readName(r *bytes.Reader) ([]byte, error) {
	n, err := readSize(r)
	if err != nil {
		return nil, err
	}
	if n > 40 {
		return nil, errLong
	}
	b := make([]byte, n)
	if _, err := io.ReadFull(r, b); err != nil {
		return nil, err
	}
	return b, nil
}

func readSeat(r io.Reader) (Seat, error) {
	var b [2]byte
	if _, err := io.ReadFull(r, b[:]); err != nil {
		return Seat{}, err
	}
	return Seat{b[0], b[1]}, nil
}

func ReadTicket(data []byte) (Ticket, error) {
	r := bytes.NewReader(data)
	kind, err := r.ReadByte()
	if err != nil {
		return Ticket{}, err
	}
	t := Ticket{Kind: kind}
	if t.Name, err = readName(r); err != nil {
		return Ticket{}, err
	}
	count, err := r.ReadByte()
	if err != nil {
		return Ticket{}, err
	}
	for i := 0; i < int(count); i++ {
		s, err := readSeat(r)
		if err != nil {
			return Ticket{}, err
		}
		t.Seats = append(t.Seats, s)
	}
	return t, nil
}

// A Gauge keeps its first error.
type Gauge struct {
	r      io.Reader
	most   uint16
	failed error
}

func (g *Gauge) take(n int) []byte {
	if g.failed != nil {
		return nil
	}
	b := make([]byte, n)
	if _, err := io.ReadFull(g.r, b); err != nil {
		g.failed = err
		return nil
	}
	return b
}

func (g *Gauge) Short() uint16 {
	b := g.take(2)
	if b == nil {
		return 0
	}
	return binary.LittleEndian.Uint16(b)
}

func (g *Gauge) Part() []byte {
	n := g.Short()
	if g.failed == nil && n > g.most {
		g.failed = errLong
	}
	if g.failed != nil {
		return nil
	}
	return g.take(int(n))
}

type Reading struct {
	Place []byte
	Value uint16
	Note  []byte
}

func ReadGauge(data []byte) (Reading, error) {
	g := &Gauge{r: bytes.NewReader(data), most: 20}
	var out Reading
	out.Place = g.Part()
	out.Value = g.Short()
	out.Note = g.Part()
	return out, g.failed
}

// ReadLines reads parts until one is empty.
func ReadLines(data []byte) (lines int, end bool, err error) {
	g := &Gauge{r: bytes.NewReader(data), most: 100}
	for !end {
		b := g.Part()
		if g.failed != nil {
			return 0, false, g.failed
		}
		if len(b) == 0 {
			end = true
			continue
		}
		lines++
	}
	return lines, end, nil
}
`

const ticketTests = `package pay

func RuleTicketShort(data []byte) bool { _, err := ReadTicket(data); return len(data) >= 3 || err != nil }

func RuleFalseTicketShort(data []byte) bool { _, err := ReadTicket(data); return len(data) >= 4 || err != nil }

func RuleTicketKind(data []byte) bool { t, err := ReadTicket(data); return err != nil || t.Kind == data[0] }

func RuleTicketName(data []byte) bool { t, _ := ReadTicket(data); return len(t.Name) <= 40 }

func RuleFalseTicketName(data []byte) bool { t, _ := ReadTicket(data); return len(t.Name) < 40 }

func RuleTicketSeats(data []byte) bool { t, _ := ReadTicket(data); return len(t.Seats) <= 255 }

func RuleTicketFits(data []byte) bool {
	t, err := ReadTicket(data)
	return err != nil || 3+len(t.Name)+2*len(t.Seats) <= len(data)
}

func RuleFalseTicketFits(data []byte) bool {
	t, err := ReadTicket(data)
	return err != nil || 4+len(t.Name)+2*len(t.Seats) <= len(data)
}

func RuleGaugeShort(data []byte) bool { _, err := ReadGauge(data); return len(data) >= 6 || err != nil }

func RuleFalseGaugeShort(data []byte) bool { _, err := ReadGauge(data); return len(data) >= 7 || err != nil }

func RuleGaugePlace(data []byte) bool { g, _ := ReadGauge(data); return len(g.Place) <= 20 }

func RuleGaugeFits(data []byte) bool {
	g, err := ReadGauge(data)
	return err != nil || len(g.Place)+len(g.Note)+6 <= len(data)
}

func RuleLinesEnd(data []byte) bool { _, end, err := ReadLines(data); return end || err != nil }

func RuleFalseLinesEnd(data []byte) bool { _, end, _ := ReadLines(data); return end }
`

// These rules need to know how far each call has read, also in a loop.
func TestReaderSummaryRules(t *testing.T) {
	proveRules(t, ticketSource, ticketTests, 14)
}
