package shop

func RuleTrayCountReadsBack(n uint16, pos uint64, width uint8, count uint64) bool {
	if width > 63 || pos&63+uint64(width) > 64 || pos >= uint64(n) {
		return true
	}
	t := NewTrays(n)
	t.Fill(pos, width, count)
	return t.Count(pos, width) == count&(1<<width-1)
}

func RuleCrateFits(n uint64) bool {
	return n > 1<<63 || CrateSize(n) >= n
}

func RuleCrateNotTooLarge(n uint64) bool {
	return n <= 1 || n > 1<<63 || CrateSize(n)/2 < n
}

func RuleCrateIsPowerOfTwo(n uint64) bool {
	size := CrateSize(n)
	return n > 1<<63 || size&(size-1) == 0
}

// No crate holds more than 1<<63 items.
func RuleCrateAlwaysFits(n uint64) bool { return CrateSize(n) >= n }

func RuleAddUsedExact(a, b uint32) bool {
	sum, ok := AddUsed(a, b)
	return !ok || uint64(sum) == uint64(a)+uint64(b)
}
