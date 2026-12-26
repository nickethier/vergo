package main

import "testing"

const partsSource = `package shop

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
	n := int(s.next())*256 + int(s.next())
	return n, !s.short
}
`

const partsTests = `package shop

func RuleSaleThenRefund(t Till, cents int64) bool {
	before := t.Cash.Cents
	if cents < 0 || before < 0 || before > 1<<40 || cents > 1<<40 {
		return true
	}
	t.Sell(cents)
	ok := t.Refund(cents)
	return ok && t.Cash.Cents == before
}
func RuleRefusedRefundChangesNothing(t Till, cents int64) bool {
	before := t
	return t.Refund(cents) || t == before
}
func RuleRefusedRefundKeeps(t Till, cents int64) bool {
	cash, moves, refunds := t.Cash.Cents, t.Cash.Moves, t.Refunds
	ok := t.Refund(cents)
	return ok || t.Cash.Cents == cash && t.Cash.Moves == moves && t.Refunds == refunds
}
func RuleRefundCounted(t Till, cents int64) bool {
	n := t.Refunds
	if !t.Refund(cents) {
		return true
	}
	return t.Refunds == n+1
}
func RuleDrawerNeverNegative(t Till, cents int64) bool {
	if t.Cash.Cents < 0 {
		return true
	}
	t.Refund(cents)
	return t.Cash.Cents >= 0
}
func RuleBankKeepsTotal(t Till, cents int64) bool {
	before := t.Cash.Cents
	got := t.Bank(cents)
	return t.Cash.Cents == before-got
}
func RuleSaleCountsRefund(t Till, cents int64) bool {
	n := t.Refunds
	t.Sell(cents)
	return t.Refunds == n
}
func RuleFalseRefundWorks(t Till, cents int64) bool { return t.Refund(cents) }
func RuleShortCode(label []byte) bool {
	_, ok := ParseCode(label)
	return ok == (len(label) >= 2)
}
func RuleCodeRange(label []byte) bool {
	n, _ := ParseCode(label)
	return n >= 0 && n < 65536
}
func RuleCodeValue(a, b byte) bool {
	n, ok := ParseCode([]byte{a, b})
	return ok && n == int(a)*256+int(b)
}
`

func TestStructPartRules(t *testing.T) {
	proveRules(t, partsSource, partsTests, 11)
}
