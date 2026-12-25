package main

import "testing"

// Rules about functions that choose between constants, read small tables,
// compare strings or structs, or shift by an unknown number of bits. Each false
// rule is a true one with the code or the bound changed.
const casesSource = `package pay

type Severity int

func (s Severity) Name() string {
	switch {
	case s < 0:
		return "debug"
	case s < 4:
		return "info"
	case s < 8:
		return "warn"
	}
	return "error"
}

func Order(name string) int {
	switch name {
	case "debug":
		return 0
	case "info":
		return 1
	case "warn":
		return 2
	case "error":
		return 3
	}
	return -1
}

func Grade(score int) string {
	if score >= 90 {
		return "A"
	} else if score >= 80 {
		return "B"
	}
	return "F"
}

var rates = map[int]float32{0: 1.5, 1: 2, 2: 4, 3: 8}

func Rate(plan int) float32 { return rates[plan] }

type Version struct {
	Major, Minor int
	Pre          string
}

func (v Version) Compare(o Version) int {
	switch {
	case v.Major < o.Major || v.Major == o.Major && v.Minor < o.Minor:
		return -1
	case v.Major != o.Major || v.Minor != o.Minor:
		return 1
	case v.Pre < o.Pre:
		return -1
	case v.Pre > o.Pre:
		return 1
	}
	return 0
}

func Newest(a, b Version) Version {
	if a.Compare(b) < 0 {
		return b
	}
	return a
}

type Span struct{ From, To string }

func (s Span) Contains(k string) bool { return s.From <= k && (s.To == "" || k < s.To) }

func (s Span) Overlaps(o Span) bool {
	return (s.To == "" || o.From < s.To) && (o.To == "" || s.From < o.To)
}

// OverlapsClosed treats the end as part of the span.
func (s Span) OverlapsClosed(o Span) bool { return o.From <= s.To && s.From <= o.To }

func First(a, b string) string {
	if b < a {
		return b
	}
	return a
}

func Low(n uint) uint32 {
	if n >= 32 {
		return 1<<32 - 1
	}
	return 1<<n - 1
}

func Field(words []uint64, at, width uint64) (uint64, bool) {
	size := uint64(len(words)) * 64
	if width > 64 || at > size || width > size-at {
		return 0, false
	}
	if width == 0 {
		return 0, true
	}
	i, off := at>>6, at&63
	v := words[i] >> off
	if off+width > 64 {
		v |= words[i+1] << (64 - off)
	}
	if width < 64 {
		v &= 1<<width - 1
	}
	return v, true
}
`

const casesTests = `package pay

func RuleSeverityOrder(a, b Severity) bool { return a > b || Order(a.Name()) <= Order(b.Name()) }
func RuleGrade(a, b int) bool              { return a < b || Grade(a) <= Grade(b) }
func RuleRate(a, b int) bool {
	return a < 0 || b > 3 || a > b || Rate(a) > 1 && Rate(a) <= Rate(b)
}
func RuleCompareAgainst(a, b Version) bool { return a.Compare(b) == -b.Compare(a) }
func RuleCompareEqual(a, b Version) bool   { return (a.Compare(b) == 0) == (a == b) }
func RuleCompareChain(a, b, c Version) bool {
	return a.Compare(b) > 0 || b.Compare(c) > 0 || a.Compare(c) <= 0
}
func RuleNewest(a, b Version) bool { n := Newest(a, b); return n == Newest(b, a) && n.Compare(a) >= 0 }
func RuleOverlaps(a, b Span, k string) bool {
	return !a.Contains(k) || !b.Contains(k) || a.Overlaps(b)
}
func RuleFirst(a, b string) bool {
	m := First(a, b)
	return m == First(b, a) && m <= a && m <= b
}
func RuleLow(a, b uint) bool { return a > b || Low(a) <= Low(b) }
func RuleField(words []uint64, at, width uint64) bool {
	v, ok := Field(words, at, width)
	return !ok || width >= 64 || v < 1<<width
}

func RuleFalseSeverityStrict(a, b Severity) bool { return a >= b || Order(a.Name()) < Order(b.Name()) }
func RuleFalseGrade(a, b int) bool               { return a < b || Grade(a) >= Grade(b) }
func RuleFalseRate(a, b int) bool                { return a < 0 || a > b || Rate(a) <= Rate(b) }
func RuleFalseCompareMajor(a, b Version) bool    { return a.Compare(b) != 0 || a.Major != b.Major }
func RuleFalseCompareChain(a, b, c Version) bool {
	return a.Compare(b) > 0 || b.Compare(c) > 0 || a.Compare(c) < 0
}
func RuleFalseOverlapsClosed(a, b Span) bool { return a.OverlapsClosed(b) == a.Overlaps(b) }
func RuleFalseFirst(a, b string) bool        { return First(a, b) < b }
func RuleFalseLow(a, b uint) bool            { return a >= b || Low(a) < Low(b) }
func RuleFalseField(words []uint64, at, width uint64) bool {
	v, ok := Field(words, at, width)
	return !ok || width >= 64 || v < 1<<width-1
}
`

func TestCaseRules(t *testing.T) {
	proveRules(t, casesSource, casesTests, 20)
}
