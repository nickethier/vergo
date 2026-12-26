package main

import "testing"

const functionsSource = `package pay

import "slices"

type Client struct { region string; retries int; log bool }

type Option func(*Client)

func WithRegion(r string) Option { return func(c *Client) { c.region = r } }
func WithRetries(n int) Option {
	if n < 0 { n = 0 }
	return func(c *Client) { c.retries = n }
}
func Quiet(c *Client) { c.log = false }

func New(options ...Option) *Client {
	c := &Client{region: "local", retries: 3, log: true}
	for _, option := range options {
		if option != nil { option(c) }
	}
	return c
}

type Reader struct { data []byte; pos int }

func (r *Reader) Next() (byte, bool) {
	if r.pos >= len(r.data) { return 0, false }
	b := r.data[r.pos]
	r.pos++
	return b, true
}

func Word(next func() (byte, bool)) (uint16, bool) {
	low, ok := next()
	if !ok { return 0, false }
	high, ok := next()
	return uint16(high)<<8 | uint16(low), ok
}

type Rate struct{ Percent int }

func (r Rate) Of(price int) int { return price / 100 * r.Percent }
func Total(price int, change func(int) int) int { return price - change(price) }

func Has(ids []int, id int) bool {
	return slices.ContainsFunc(ids, func(x int) bool { return x == id })
}
`

const functionsTests = `package pay

func RuleRegion(r string) bool { return New(WithRegion(r)).region == r }
func RuleDefaults(r string) bool { c := New(WithRegion(r)); return c.retries == 3 && c.log }
func RuleRetries(r string, n int) bool { return New(WithRetries(n), WithRegion(r)).retries >= 0 }
func RuleQuiet(r string) bool { return !New(WithRegion(r), Quiet).log }
func RuleStillLogs(r string, n int) bool { return New(WithRegion(r), nil, WithRetries(n)).log }
func RuleLastWins(a, b string) bool { return New(WithRegion(a), WithRegion(b)).region == b }
func RuleWord(a, b byte) bool {
	r := &Reader{data: []byte{a, b}}
	w, ok := Word(r.Next)
	return ok && byte(w) == a && byte(w>>8) == b && r.pos == 2
}
func RuleShortWord(data []byte) bool {
	r := &Reader{data: data}
	_, ok := Word(r.Next)
	return ok == (len(data) >= 2)
}
func RuleKeepsRate(price int) bool {
	r := Rate{Percent: 0}
	change := r.Of
	r.Percent = 50
	return Total(price, change) == price
}
func RuleHas(ids []int, i int) bool { return i < 0 || i >= len(ids) || Has(ids, ids[i]) }

func RuleFalseFirstWins(a, b string) bool { return New(WithRegion(a), WithRegion(b)).region == a }
func RuleFalseRetries(n int) bool { return New(WithRetries(n)).retries == n }
func RuleFalseWord(a, b byte) bool {
	r := &Reader{data: []byte{a, b}}
	w, _ := Word(r.Next)
	return byte(w) == b
}
func RuleFalseLateRate(price int) bool {
	r := Rate{Percent: 50}
	change := r.Of
	r.Percent = 0
	return Total(price, change) == price
}
`

func TestFunctionValueRules(t *testing.T) {
	proveRules(t, functionsSource, functionsTests, 14)
}

const sharedSource = `package pay

// each calls f for every item.
func each[T any](items []T, f func(T)) {
	for _, item := range items {
		f(item)
	}
}

// HighestPrice returns the highest price, or 0.
func HighestPrice(prices []int) int {
	best := 0
	each(prices, func(p int) {
		if p > best {
			best = p
		}
	})
	return best
}

// CountAbove counts the prices above a limit.
func CountAbove(prices []int, limit int) int {
	n := 0
	each(prices, func(p int) {
		if p > limit {
			n++
		}
	})
	return n
}

// Receipt adds lines while there is room.
func Receipt(first, second, third int) (total int, skipped int) {
	sum, left := 0, 0
	add := func(price int) {
		if price < 0 || sum > 1000-price {
			left++
			return
		}
		sum += price
	}
	add(first)
	add(second)
	add(third)
	return sum, left
}

// Tickets returns three numbers in a row.
func Tickets(last uint16) (uint16, uint16, uint16) {
	next := func() uint16 { last++; return last }
	a := next()
	b := next()
	c := next()
	return a, b, c
}

// Labels joins the parts that are not empty.
func Labels(size, color string) string {
	out := ""
	add := func(part string) {
		if part != "" {
			out += "/" + part
		}
	}
	add(size)
	add(color)
	return out
}

func Copies(prices []int) []int {
	var out []int
	each(prices, func(p int) { out = append(out, p) })
	return out
}
`

const sharedTests = `package pay

func RuleHighestPrice(prices []int, i int) bool {
	return i < 0 || i >= len(prices) || prices[i] <= HighestPrice(prices)
}

func RuleCountAbove(prices []int, limit int) bool {
	n := CountAbove(prices, limit)
	return n >= 0 && n <= len(prices)
}

func RuleReceiptFits(a, b, c int) bool {
	total, _ := Receipt(a, b, c)
	return total >= 0 && total <= 1000
}

func RuleReceiptCounts(a, b, c int) bool {
	total, skipped := Receipt(a, b, c)
	return skipped < 3 || total == 0
}

func RuleFalseReceiptKeepsAll(a, b, c int) bool {
	_, skipped := Receipt(a, b, c)
	return skipped == 0
}

func RuleTicketsDiffer(last uint16) bool {
	a, b, c := Tickets(last)
	return a != b && b != c && a != c
}

func RuleFalseTicketsGrow(last uint16) bool {
	a, b, _ := Tickets(last)
	return a < b
}

func RuleLabelsOne(size string) bool { return size == "" || Labels(size, "") == "/"+size }

func RuleCopiesLength(prices []int) bool { return len(Copies(prices)) == len(prices) }
`

// The literals in this code change numbers, a slice and a text around them.
func TestSharedVariableRules(t *testing.T) {
	proveRules(t, sharedSource, sharedTests, 9)
}
