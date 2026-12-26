package main

import "testing"

const interfaceSource = `package pay

import (
	"bytes"
	"errors"
	"io"
	"strings"
)

// Number reads a setting that can come as one of several types.
func Number(v any, other int64) int64 {
	switch x := v.(type) {
	case int64:
		return x
	case int:
		return int64(x)
	case bool:
		if x {
			return 1
		}
		return 0
	case string:
		if x == "" {
			return 0
		}
	}
	return other
}

func Kind(v any) string {
	switch v.(type) {
	case nil:
		return "none"
	case string:
		return "text"
	case int, int64:
		return "number"
	}
	return "other"
}

func Text(v any) (string, error) {
	s, ok := v.(string)
	if !ok {
		return "", errors.New("not a text")
	}
	return strings.TrimPrefix(s, "text:"), nil
}

// Method holds one way to pay, as protobuf does for oneof.
type Method interface{ isMethod() }
type Card struct {
	Number string
	Limit  int64
}
type Cash struct{ Coins bool }
type Transfer struct{ Fee int64 }

func (*Card) isMethod()    {}
func (*Cash) isMethod()    {}
func (Transfer) isMethod() {}

type Payment struct {
	Cents  int64
	Method Method
}

func (p *Payment) GetMethod() Method {
	if p == nil {
		return nil
	}
	return p.Method
}

func (p *Payment) GetCard() *Card {
	if c, ok := p.GetMethod().(*Card); ok {
		return c
	}
	return nil
}

func Total(p Payment) int64 {
	switch m := p.Method.(type) {
	case *Card:
		if m != nil && m.Limit < p.Cents {
			return m.Limit
		}
	case Transfer:
		return p.Cents - m.Fee
	}
	return p.Cents
}

func PayByCard(cents int64, number string) *Payment {
	return &Payment{Cents: cents, Method: &Card{Number: number, Limit: 1000}}
}

func Choose(cents int64) Method {
	if cents > 1000 {
		return Transfer{Fee: 5}
	}
	return &Cash{Coins: cents < 5}
}

func Cards(ps []Payment) int {
	n := 0
	for _, p := range ps {
		if _, ok := p.Method.(*Card); ok {
			n++
		}
	}
	return n
}

type Source struct{ r io.Reader }

func NewSource(r io.Reader) *Source { return &Source{r: r} }
func (s *Source) Open() bool        { return s != nil && s.r != nil }
func FromBytes(b []byte) *Source    { return NewSource(bytes.NewReader(b)) }
`

const interfaceTests = `package pay

import "io"

func RuleNumberKeepsInt(n, other int64) bool    { return Number(n, other) == n }
func RuleNumberText(s string, other int64) bool { return s == "" || Number(s, other) == other }
func RuleNumberNil(other int64) bool            { return Number(nil, other) == other }
func RuleNumberSame(v any, a, b int64) bool     { return a != b || Number(v, a) == Number(v, b) }
func RuleKindNone(v any) bool                   { return (Kind(v) == "none") == (v == nil) }
func RuleKindText(v any) bool                   { _, ok := v.(string); return ok == (Kind(v) == "text") }
func RuleKindOther(x float64) bool              { return Kind(x) == "other" }
func RuleTextFails(v any) bool                  { _, err := Text(v); _, ok := v.(string); return ok == (err == nil) }
func RuleTextShorter(s string) bool             { t, err := Text(s); return err == nil && len(t) <= len(s) }
func RuleCardFound(cents int64, number string) bool {
	c := PayByCard(cents, number).GetCard()
	return c != nil && c.Number == number
}
func RuleCardOnly(p *Payment) bool          { _, ok := p.GetMethod().(*Card); return ok || p.GetCard() == nil }
func RuleTotalCash(p Payment) bool          { _, ok := p.Method.(*Cash); return !ok || Total(p) == p.Cents }
func RuleTotalNotMore(p Payment) bool {
	if t, ok := p.Method.(Transfer); ok && (t.Fee < 0 || p.Cents < 0) {
		return true
	}
	return Total(p) <= p.Cents
}
func RuleChooseAlways(cents int64) bool     { return Choose(cents) != nil }
func RuleChooseTransfer(cents int64) bool   { _, ok := Choose(cents).(Transfer); return ok == (cents > 1000) }
func RuleCardsBounded(ps []Payment) bool    { n := Cards(ps); return 0 <= n && n <= len(ps) }
func RuleCardsOne(p Payment) bool { return (Cards([]Payment{p}) == 1) == isCard(p) }
func RuleSourceOpen(r io.Reader) bool       { return NewSource(r).Open() == (r != nil) }
func RuleSourceBytes(b []byte) bool         { return FromBytes(b).Open() }

func isCard(p Payment) bool { _, ok := p.Method.(*Card); return ok }

func RuleFalseNumber(v any, other int64) bool { return Number(v, other) == other }
func RuleFalseKind(v any) bool                { return Kind(v) != "other" }
func RuleFalseCard(p *Payment) bool           { return p.GetCard() == nil }
func RuleFalseTotal(p Payment) bool           { return Total(p) <= p.Cents }
`

func TestInterfaceRules(t *testing.T) {
	proveRules(t, interfaceSource, interfaceTests, 23)
}
