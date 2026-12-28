package shop

import (
	"errors"
	"strconv"
	"strings"
)

// Entry has the amounts that one customer owes.
type Entry struct {
	Customer string
	Amounts  []int
	Notes    []string
	Closed   bool
}

// Ledger has an entry for each customer, in the order of their first purchase.
type Ledger struct {
	entries  []Entry
	rejected int
}

var ErrClosedEntry = errors.New("the entry is closed")

func (l *Ledger) find(customer string) int {
	for i := range l.entries {
		if l.entries[i].Customer == customer {
			return i
		}
	}
	return -1
}

// Owe adds an amount to the entry of a customer.
func (l *Ledger) Owe(customer string, amount int) error {
	i := l.find(customer)
	if i < 0 {
		l.entries = append(l.entries, Entry{Customer: customer, Amounts: []int{amount}})
		return nil
	}
	e := &l.entries[i]
	if e.Closed {
		l.rejected++
		return ErrClosedEntry
	}
	e.Amounts = append(e.Amounts, amount)
	return nil
}

// Close closes an entry with a note.
func (l *Ledger) Close(customer, note string) bool {
	for i := range l.entries {
		e := &l.entries[i]
		if e.Customer == customer && !e.Closed {
			e.Closed = true
			e.Notes = append(e.Notes, note)
			return true
		}
	}
	return false
}

// Settle keeps the entries that are open. It uses the memory of the old list.
func (l *Ledger) Settle() int {
	open := l.entries[:0]
	for _, e := range l.entries {
		if !e.Closed {
			open = append(open, e)
		}
	}
	settled := len(l.entries) - len(open)
	l.entries = open
	return settled
}

// Terms says how a customer pays.
type Terms struct {
	Days  int
	Limit int
	Name  string
}

// NewTerms makes terms with at least one day.
func NewTerms(name string, days, limit int) *Terms {
	t := &Terms{Name: name, Limit: 100}
	t.Days = max(days, 1)
	if limit > 0 {
		t.Limit = limit
	}
	return t
}

// HideCard hides the first part of a card number that has dashes.
func HideCard(card string) string {
	parts := strings.Split(card, "-")
	parts[0] = "****"
	return strings.Join(parts, "-")
}

// Slot returns the name of a slot with four hexadecimal digits.
func Slot(n uint16) string {
	const digits = "0123456789abcdef"
	var name [4]byte
	for i := 3; i >= 0; i-- {
		name[i] = digits[n&15]
		n >>= 4
	}
	return string(name[:])
}

// TotalLine returns a line of a receipt.
func TotalLine(cents int64) string {
	var line [32]byte
	out := append(line[:0], "total "...)
	return string(strconv.AppendInt(out, cents, 10))
}

// Visits counts the visits on each day of the week.
type Visits struct {
	days [7]int
	all  int
}

func (v *Visits) Add(day uint) {
	v.days[day%7]++
	v.all++
}

// DropBelow forgets the amounts of an entry that are below limit.
func (e *Entry) DropBelow(limit int) {
	var kept []int
	for _, a := range e.Amounts {
		if a >= limit {
			kept = append(kept, a)
		}
	}
	e.Amounts = kept
}

// Loud writes a coupon code with capital letters.
func Loud(code string) string {
	b := []byte(code)
	for i, c := range b {
		if c >= 'a' && c <= 'z' {
			b[i] = c - 'a' + 'A'
		}
	}
	return string(b)
}
