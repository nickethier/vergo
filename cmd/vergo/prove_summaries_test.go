package main

import (
	"context"
	"os"
	"os/exec"
	"testing"
	"time"

	"github.com/nickethier/vergo/internal/core"
)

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

// A Scroll is a cursor of its own.
type Scroll struct {
	text []byte
	at   int
	bad  bool
}

func (s *Scroll) next() byte {
	if s.at >= len(s.text) {
		s.bad = true
		return 0
	}
	c := s.text[s.at]
	s.at++
	return c
}

func (s *Scroll) digits() (n int) {
	for i := 0; i < 2; i++ {
		c := s.next()
		if c < '0' || c > '9' {
			s.bad = true
			return 0
		}
		n = 10*n + int(c-'0')
	}
	return n
}

// ReadClock reads a time such as 09:30.
func ReadClock(text []byte) (hour, minute int, ok bool) {
	s := &Scroll{text: text}
	hour = s.digits()
	if s.next() != ':' {
		return 0, 0, false
	}
	minute = s.digits()
	return hour, minute, !s.bad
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

func RuleTicketKind(data []byte) bool { t, err := ReadTicket(data); return err != nil || t.Kind == data[0] }

func RuleTicketName(data []byte) bool { t, _ := ReadTicket(data); return len(t.Name) <= 40 }

func RuleTicketSeats(data []byte) bool { t, _ := ReadTicket(data); return len(t.Seats) <= 255 }

func RuleTicketFits(data []byte) bool {
	t, err := ReadTicket(data)
	return err != nil || 3+len(t.Name)+2*len(t.Seats) <= len(data)
}

func RuleGaugeShort(data []byte) bool { _, err := ReadGauge(data); return len(data) >= 6 || err != nil }

func RuleGaugePlace(data []byte) bool { g, _ := ReadGauge(data); return len(g.Place) <= 20 }

func RuleGaugeFits(data []byte) bool {
	g, err := ReadGauge(data)
	return err != nil || len(g.Place)+len(g.Note)+6 <= len(data)
}

func RuleClockShort(text []byte) bool { _, _, ok := ReadClock(text); return !ok || len(text) >= 5 }

func RuleLinesEnd(data []byte) bool { _, end, err := ReadLines(data); return end || err != nil }
`

// Each of these is wrong for a few messages.
const wrongTicketTests = `package pay

func RuleFalseTicketShort(data []byte) bool { _, err := ReadTicket(data); return len(data) >= 4 || err != nil }

func RuleFalseTicketName(data []byte) bool { t, _ := ReadTicket(data); return len(t.Name) < 40 }

func RuleFalseTicketFits(data []byte) bool {
	t, err := ReadTicket(data)
	return err != nil || 4+len(t.Name)+2*len(t.Seats) <= len(data)
}

func RuleFalseGaugeShort(data []byte) bool { _, err := ReadGauge(data); return len(data) >= 7 || err != nil }

func RuleFalseClockShort(text []byte) bool { _, _, ok := ReadClock(text); return !ok || len(text) >= 6 }

func RuleFalseLinesEnd(data []byte) bool { _, end, _ := ReadLines(data); return end }
`

// These rules need to know how far each call has read, also in a loop.
func TestReaderSummaryRules(t *testing.T) {
	proveRules(t, ticketSource, ticketTests, 10)
}

// A summary must not say more than the code does. The other proofs of these rules
// take long, so this gives up after a while.
func TestWrongReaderSummaryRules(t *testing.T) {
	if _, err := exec.LookPath("lean"); err != nil {
		t.Skip("Lean is not installed")
	}
	t.Chdir(t.TempDir())
	t.Setenv("GOWORK", "off")
	for name, source := range map[string]string{
		"go.mod": "module example.org/pay\n\ngo 1.26\n", "pay.go": ticketSource, "pay_test.go": wrongTicketTests,
	} {
		if err := os.WriteFile(name, []byte(source), 0644); err != nil {
			t.Fatal(err)
		}
	}
	found, _, err := core.LoadRules(".", nil)
	if err != nil {
		t.Fatal(err)
	}
	if len(found.Rules) != 6 {
		t.Fatalf("%d rules", len(found.Rules))
	}
	for _, rule := range found.Rules {
		var r provedRule
		r.proveWithin(context.Background(), 45*time.Second, rule, func(string) {})
		if r.Status != ruleUnproved || r.Reason.Code == "check_error" {
			t.Errorf("%s: %s %+v", rule.Name, r.Status, r.Reason)
		}
	}
}
