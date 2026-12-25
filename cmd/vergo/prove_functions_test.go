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
