package shop

import (
	"errors"
	"fmt"
	"time"
)

// Warehouse is code from outside, such as a database.
type Warehouse interface {
	Units(sku string) (int, error)
	Note(text string)
}

var errNoStock = errors.New("no stock")

// Reserve returns how many of the wanted units can be sold.
func Reserve(w Warehouse, sku string, want int) (int, error) {
	if want <= 0 {
		return 0, nil
	}
	have, err := w.Units(sku)
	if err != nil {
		return 0, err
	}
	if have <= 0 {
		w.Note("sold out")
		return 0, errNoStock
	}
	return min(have, want), nil
}

// ReserveRetry asks again after an error.
func ReserveRetry(w Warehouse, sku string, want, tries int) (int, error) {
	for range tries {
		if n, err := Reserve(w, sku, want); err == nil {
			return n, nil
		}
	}
	return 0, errNoStock
}

// Quotes finds prices with a function that it gets.
type Quotes struct {
	price func(sku string) int64
	most  int64
}

func (q Quotes) Quote(sku string) int64 { return min(max(q.price(sku), 0), q.most) }

// Turnstile allows a few calls each second.
type Turnstile struct {
	now   func() int64
	since int64
	left  int
}

const callsEachSecond = 5

func (t *Turnstile) Allow() bool {
	if now := t.now(); now != t.since {
		t.since, t.left = now, callsEachSecond
	}
	if t.left <= 0 {
		return false
	}
	t.left--
	return true
}

// Offer ends at some time.
type Offer struct {
	Ends    time.Time
	Percent int
}

func (o Offer) Discount() int {
	if time.Now().After(o.Ends) {
		return 0
	}
	return min(max(o.Percent, 0), 100)
}

// Alarm goes off again only after a while.
type Alarm struct {
	clock func() time.Time
	last  time.Time
	every time.Duration
}

func (a *Alarm) Ring() bool {
	now := a.clock()
	if now.Sub(a.last) < a.every {
		return false
	}
	a.last = now
	return true
}

// ErrUnknownItem is what a warehouse returns for an item that it never had.
var ErrUnknownItem = errors.New("unknown item")

// Stocked takes an unknown item for one that is sold out.
func Stocked(w Warehouse, sku string) (bool, error) {
	n, err := w.Units(sku)
	switch {
	case errors.Is(err, ErrUnknownItem):
		return false, nil
	case err != nil:
		return false, fmt.Errorf("stock of %s: %w", sku, err)
	}
	return n > 0, nil
}
