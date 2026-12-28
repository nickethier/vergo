package usage

import (
	"math"
)

type Usage struct {
	In, Out int64
	Cost    *float64
}

func AddUsage(a, b *Usage) (*Usage, bool) {
	if b == nil {
		return a, true
	}
	if a == nil {
		cp := *b
		return &cp, true
	}
	if a.In > math.MaxInt64-b.In || b.Out > math.MaxInt64-a.Out {
		return a, false
	}
	res := &Usage{In: a.In + b.In, Out: a.Out + b.Out}
	if a.Cost != nil && b.Cost != nil {
		c := *a.Cost + *b.Cost
		if math.IsInf(c, 0) || math.IsNaN(c) {
			return res, false
		}
		res.Cost = &c
	}
	return res, true
}
func RuleAddUsageNoOverflow(aIn, aOut, bIn, bOut int64) bool {
	if aIn < 0 || aOut < 0 || bIn < 0 || bOut < 0 {
		return true
	}
	got, ok := AddUsage(&Usage{In: aIn, Out: aOut}, &Usage{In: bIn, Out: bOut})
	if !(aIn <= math.MaxInt64-bIn && aOut <= math.MaxInt64-bOut) {
		return !ok
	}
	return ok && got != nil && got.In == aIn+bIn && got.Out == aOut+bOut
}
