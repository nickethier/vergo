package main

import "testing"

const sealedSource = `package pay

// discount lowers a price. No other package can implement it.
type discount interface {
	apply(cents int64) int64
	label() string
}
type percent struct{ Off int64 }
type fixed struct{ Cents int64 }
type voucher struct {
	Code string
	Left int64
}
type none struct{}

func (p percent) apply(cents int64) int64 {
	if p.Off < 0 || p.Off > 100 || cents < 0 {
		return cents
	}
	return cents - cents/100*p.Off
}
func (f fixed) apply(cents int64) int64 {
	if f.Cents < 0 || f.Cents > cents {
		return cents
	}
	return cents - f.Cents
}
func (v *voucher) apply(cents int64) int64 {
	if v == nil || v.Left < cents || cents < 0 {
		return cents
	}
	return 0
}
func (none) apply(cents int64) int64 { return cents }

func (percent) label() string    { return "percent" }
func (fixed) label() string      { return "fixed" }
func (v *voucher) label() string { return "voucher " + v.Code }
func (none) label() string       { return "none" }

func Price(d discount, cents int64) int64 {
	if d == nil {
		return cents
	}
	return d.apply(cents)
}
func Label(d discount) string { return d.label() }

// Kind has no default case that a value can reach.
func Kind(d discount) int {
	switch d.(type) {
	case nil:
		return 0
	case percent, *percent:
		return 1
	case fixed, *fixed:
		return 2
	case *voucher:
		return 3
	case none, *none:
		return 4
	}
	panic("unreachable")
}

type Line struct {
	Cents int64
	off   discount
}

func (l Line) Due() int64 { return Price(l.off, l.Cents) }

func Voucher(code string) discount { return &voucher{Code: code, Left: 1000} }

// Event is exported, and so are its types. Their methods accept nil.
type Event interface{ weight() int64 }
type Click struct{ Count int64 }
type Scroll struct{ Lines int64 }

func (c *Click) weight() int64 {
	if c == nil {
		return 0
	}
	return c.Count
}
func (s *Scroll) weight() int64 {
	if s == nil || s.Lines < 10 {
		return 0
	}
	return 1
}

func Heavy(es []Event) int {
	n := 0
	for _, e := range es {
		if e != nil && e.weight() > 0 {
			n++
		}
	}
	return n
}
`

const sealedTests = `package pay

import "strings"

// broken reports whether d is a pointer that a value method cannot follow.
func broken(d discount) bool {
	switch d := d.(type) {
	case *percent:
		return d == nil
	case *fixed:
		return d == nil
	case *none:
		return d == nil
	}
	return false
}

func RuleNotMore(d discount, cents int64) bool     { return broken(d) || cents < 0 || Price(d, cents) <= cents }
func RuleNilKeeps(cents int64) bool                { return Price(nil, cents) == cents }
func RuleNoneKeeps(cents int64) bool               { return Price(none{}, cents) == cents }
func RuleFixed(off, cents int64) bool              { return off < 0 || off > cents || Price(fixed{off}, cents) == cents-off }
func RuleVoucher(v *voucher, cents int64) bool     { return v == nil || cents < 0 || v.Left < cents || Price(v, cents) == 0 }
func RulePointerSame(p percent, cents int64) bool  { return Price(&p, cents) == Price(p, cents) }
func RuleKindKnown(d discount) bool                { k := Kind(d); return 0 <= k && k <= 4 }
func RuleKindNil(d discount) bool                  { return (Kind(d) == 0) == (d == nil) }
func RuleLabelVoucher(d discount) bool {
	v, ok := d.(*voucher)
	return !ok || v == nil || strings.HasPrefix(Label(d), "voucher ")
}
func RuleLabelSome(d discount) bool {
	if v, ok := d.(*voucher); d == nil || broken(d) || ok && v == nil {
		return true
	}
	return Label(d) != ""
}
func RuleDue(l Line) bool               { return broken(l.off) || l.Cents < 0 || l.Due() <= l.Cents }
func RuleMadeVoucher(code string) bool  { return Price(Voucher(code), 500) == 0 }
func RuleHeavy(es []Event) bool { n := Heavy(es); return 0 <= n && n <= len(es) }
func RuleHeavyEmpty(es []Event) bool { return len(es) != 0 || Heavy(es) == 0 }
func RuleScroll(e Event) bool { s, ok := e.(*Scroll); return !ok || e.weight() == 0 || s.Lines >= 10 }

func RuleFalseLabel(d discount) bool               { return d == nil || Label(d) != "" }
func RuleFalseMore(d discount, cents int64) bool   { return broken(d) || Price(d, cents) < cents }
func RuleFalseKind(d discount) bool                { return Kind(d) != 4 }
func RuleFalseNil(cents int64) bool                { return Price((*fixed)(nil), cents) == cents }
`

func TestSealedRules(t *testing.T) {
	proveRules(t, sealedSource, sealedTests, 19)
}
