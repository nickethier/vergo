package paging

import "math/bits"

const pageSize = 10

func EffectivePage(requested, count int) int {
	if count == 0 {
		return 1
	}
	return min(max(1, requested), 1+(count-1)/pageSize)
}

func PageBounds(page, count int) (int, int) {
	start := (page - 1) * pageSize
	return start, start + min(pageSize, count-start)
}

func RulePageBounds(requested, count int) bool {
	if count < 0 {
		return true
	}
	p := EffectivePage(requested, count)
	s, e := PageBounds(p, count)
	return p >= 1 && s >= 0 && s <= e && e <= count && e-s <= pageSize
}

func LowMask(n uint8) uint64 { return (uint64(1) << n) - 1 }

func RuleLowMask(n uint8) bool {
	return n > 64 || bits.OnesCount64(LowMask(n)) == int(n)
}
