package shop

func RuleUrgentFirst(a, b Urgency) bool  { return a > b || Queue(a.Label()) <= Queue(b.Label()) }
func RuleUrgencyHasQueue(u Urgency) bool { return Queue(u.Label()) >= 0 }
func RuleTierRateGrows(a, b int) bool {
	if a < 0 || b > 4 || a > b {
		return true
	}
	return TierRate(a) >= 1 && TierRate(a) <= TierRate(b)
}
func RuleBinOrderReverses(a, b Bin) bool { return a.Compare(b) == -b.Compare(a) }
func RuleBinOrderChains(a, b, c Bin) bool {
	return a.Compare(b) > 0 || b.Compare(c) > 0 || a.Compare(c) <= 0
}
func RuleFieldFits(words []uint64, at, width uint64) bool {
	v, ok := ReadField(words, at, width)
	return !ok || width >= 64 || v < 1<<width
}
