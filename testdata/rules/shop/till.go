package shop

import "bytes"

// Drawer holds the cash of a till.
type Drawer struct {
	Cents int64
	Moves int
}

func (d *Drawer) put(cents int64) {
	d.Cents += cents
	d.Moves++
}

// take leaves the drawer alone if it holds too little.
func (d *Drawer) take(cents int64) bool {
	if cents < 0 || cents > d.Cents {
		return false
	}
	d.Cents -= cents
	d.Moves++
	return true
}

// Till counts the sales and refunds that went through its drawer.
type Till struct {
	Cash    Drawer
	Sales   int
	Refunds int
}

func (t *Till) Sell(cents int64) {
	t.Sales++
	t.Cash.put(cents)
}

// Refund pays back in cash if the drawer holds enough.
func (t *Till) Refund(cents int64) bool {
	if !t.Cash.take(cents) {
		return false
	}
	t.Refunds++
	return true
}

func handOver(from *Drawer, cents int64) int64 {
	if !from.take(cents) {
		return 0
	}
	return cents
}

// Bank takes money out without a refund.
func (t *Till) Bank(cents int64) int64 { return handOver(&t.Cash, cents) }

// Scan reads the code on a label.
type Scan struct {
	in    bytes.Reader
	short bool
}

func (s *Scan) next() byte {
	b, err := s.in.ReadByte()
	if err != nil {
		s.short = true
	}
	return b
}

// ParseCode returns the number in the first two bytes. It fails for a shorter code.
func ParseCode(label []byte) (int, bool) {
	var s Scan
	s.in.Reset(label)
	n := int(s.next())<<8 + int(s.next())
	return n, !s.short
}
