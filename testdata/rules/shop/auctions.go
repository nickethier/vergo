package shop

import (
	"bytes"
	"errors"
	"time"
)

// Bid is an offer in an auction.
type Bid struct {
	Bidder int
	Cents  int
}

// HighestBid returns the first of the highest bids, or nil if there is none.
func HighestBid(bids []Bid) *Bid {
	var top *Bid
	for i := range bids {
		if top == nil || bids[i].Cents > top.Cents {
			top = &bids[i]
		}
	}
	return top
}

// PriceSpan holds the lowest and the highest price of a list.
type PriceSpan struct {
	Low, High int
	Known     bool
}

// SpanOf returns the span of prices.
func SpanOf(prices []int) PriceSpan {
	var s PriceSpan
	for _, p := range prices {
		if !s.Known {
			s = PriceSpan{p, p, true}
			continue
		}
		s.Low = min(s.Low, p)
		s.High = max(s.High, p)
	}
	return s
}

// Trend counts how often a price went up and down.
type Trend struct{ Up, Down, Same int }

func (t *Trend) note(change int) {
	if change > 0 {
		t.Up++
	} else if change < 0 {
		t.Down++
	} else {
		t.Same++
	}
}

// TrendOf counts the changes of a price.
func TrendOf(changes []int) Trend {
	var t Trend
	for _, c := range changes {
		t.note(c)
	}
	return t
}

// ByteAfter returns the byte that follows a header of n bytes.
func ByteAfter(data []byte, n int) (byte, error) {
	r := bytes.NewReader(data)
	for i := 0; i < n; i++ {
		if _, err := r.ReadByte(); err != nil {
			return 0, err
		}
	}
	return r.ReadByte()
}

// BidPause is how long a bidder waits before trying again.
func BidPause(try int) time.Duration {
	d := 50 * time.Millisecond
	for range try {
		d *= 3
	}
	return d
}

// LotNumber reads the number of a lot from its first two bytes.
func LotNumber(b []byte) (int, error) {
	if len(b) < 2 {
		return 0, errors.New("short lot number")
	}
	return int(b[0])<<8 | int(b[1]), nil
}
