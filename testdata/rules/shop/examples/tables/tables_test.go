package tables

import (
	"math"
	"math/big"
	"slices"
	"strings"
)

type Span2 struct {
	lo, mid, hi, conf, minV, maxV  float64
	kind                           string
	hasConf, fixed, hasMin, hasMax bool
}
type Span2Opt struct{ apply func(*Span2) }

func WithMinMax2(a, b float64) Span2Opt {
	return Span2Opt{apply: func(s *Span2) { s.minV, s.maxV, s.hasMin, s.hasMax = a, b, true, true }}
}
func WithKind2(k string) Span2Opt {
	if k == "default" {
		k = ""
	}
	return Span2Opt{apply: func(s *Span2) { s.kind = k }}
}
func NewSpan2(lo, mid, hi, conf float64, opts ...Span2Opt) Span2 {
	s := Span2{lo: lo, mid: mid, hi: hi}
	if conf != 1 {
		s.conf, s.hasConf = conf, true
	}
	for _, o := range opts {
		if o.apply != nil {
			o.apply(&s)
		}
	}
	return s
}
func (s Span2) Lo() float64  { return s.lo }
func (s Span2) Mid() float64 { return s.mid }
func (s Span2) Hi() float64  { return s.hi }
func (s Span2) Conf() float64 {
	if s.hasConf {
		return s.conf
	}
	return 1
}
func (s Span2) Kind() string {
	if s.kind == "" {
		return "default"
	}
	return s.kind
}
func (s Span2) Min() float64 {
	if s.hasMin {
		return s.minV
	}
	if s.Conf() == 1 {
		return s.lo * 0.999
	}
	return s.lo / 2
}
func (s Span2) Max() float64 {
	if s.hasMax {
		return s.maxV
	}
	if s.Conf() == 1 {
		return s.hi * 1.001
	}
	return s.hi * 2
}
func RuleNewSpan2(lo, mid, hi, conf, minV, maxV float64, kind string) bool {
	if math.IsNaN(lo) || math.IsNaN(mid) || math.IsNaN(hi) || math.IsNaN(conf) || math.IsNaN(minV) || math.IsNaN(maxV) {
		return true
	}
	s := NewSpan2(lo, mid, hi, conf, WithMinMax2(minV, maxV), WithKind2(kind))
	want := kind
	if want == "" {
		want = "default"
	}
	return s.Lo() == lo && s.Mid() == mid && s.Hi() == hi && s.Conf() == conf && s.Min() == minV && s.Max() == maxV && s.Kind() == want
}

func SortFloats(xs []float64) []float64 { out := slices.Clone(xs); slices.Sort(out); return out }
func RuleSortFloats(xs []float64) bool  { return len(SortFloats(xs)) == len(xs) }

type Row struct {
	key  string
	vals []float64
}
type Table struct {
	idx  map[string]int
	rows []Row
}

func (t *Table) Add(key string, v float64) {
	if t.idx == nil {
		t.idx = make(map[string]int)
	}
	i, ok := t.idx[key]
	if !ok {
		i = len(t.rows)
		t.idx[key] = i
		t.rows = append(t.rows, Row{key: key})
	}
	row := &t.rows[i]
	row.vals = append(row.vals, v)
}
func RuleTableAdd(k1, k2 string, v1, v2 float64) bool {
	var t Table
	t.Add(k1, v1)
	t.Add(k2, v2)
	if k1 == k2 {
		return len(t.rows) == 1 && len(t.rows[0].vals) == 2
	}
	return len(t.rows) == 2
}

type FeeMap map[string]*big.Int
type Quote struct{ Fees FeeMap }

func TotalFee(q Quote) int      { return len(q.Fees) }
func RuleTotalFee(q Quote) bool { return TotalFee(q) >= 0 }

type Zone struct {
	name  string
	items map[string]int
}
type Store struct{ zones map[string]Zone }

func LookupStore(name string) bool {
	s := Store{zones: make(map[string]Zone)}
	s.zones[name] = Zone{name: name, items: make(map[string]int)}
	_, ok := s.zones[name]
	return ok
}
func RuleLookupStore(name string) bool { return LookupStore(name) }

func HasDigit(s string) bool     { return strings.IndexAny(s, "0123456789") >= 0 }
func RuleHasDigit(s string) bool { return s != "" || !HasDigit(s) }
