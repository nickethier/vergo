package boxes

import (
	"iter"
	"math"
	"math/bits"
)

func ceilPow2(n int) int {
	if n == 0 {
		return 1
	}
	w := bits.Len(uint(n - 1))
	if w >= bits.UintSize-1 {
		return math.MaxInt
	}
	return 1 << w
}
func isPow2(n int) bool { return n > 0 && n == ceilPow2(n) && n&(n-1) == 0 }
func RuleCeilPow2(n int) bool {
	if n < 0 {
		return true
	}
	r := ceilPow2(n)
	if r < n {
		return false
	}
	if r == math.MaxInt {
		return n > (1 << 62)
	}
	return isPow2(r) && (n == 0 && r == 1 || r/2 < n)
}

type Box struct{ Val, Low, High float64 }
type BoxOpt struct{ apply func(*Box) }

func WithRange(lo, hi float64) BoxOpt { return BoxOpt{apply: func(b *Box) { b.Low, b.High = lo, hi }} }
func MakeBox(v float64, opts ...BoxOpt) Box {
	b := Box{Val: v}
	for _, o := range opts {
		if o.apply != nil {
			o.apply(&b)
		}
	}
	return b
}
func BuildBounded(v float64) Box { return MakeBox(v, WithRange(v, v)) }
func RuleBuildBounded(v float64) bool {
	if math.IsNaN(v) {
		return true
	}
	b := BuildBounded(v)
	return b.Low == v && b.High == v
}

type Entry struct {
	Key  string
	Val  float64
	Meta any
}
type Bucket struct{ keys []string }

func (b *Bucket) Add(items []Entry) {
	for _, it := range items {
		b.keys = append(b.keys, it.Key)
	}
}
func RuleBucketAdd(a, b Entry) bool {
	var bk Bucket
	bk.Add([]Entry{a})
	bk.Add([]Entry{b})
	return len(bk.keys) == 2
}

type Ledger struct{ A, B []float64 }

func (l Ledger) All() iter.Seq[float64] {
	return func(yield func(float64) bool) {
		for _, v := range l.A {
			if !yield(v) {
				return
			}
		}
		for _, v := range l.B {
			if !yield(v) {
				return
			}
		}
	}
}
func (l Ledger) Total() float64 {
	var s float64
	for v := range l.All() {
		s += v
	}
	return s
}
func RuleLedgerTotal(l Ledger) bool {
	if len(l.A) == 0 && len(l.B) == 0 {
		return l.Total() == 0
	}
	return true
}
