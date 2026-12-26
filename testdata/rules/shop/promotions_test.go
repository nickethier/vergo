package shop

func RulePromotionNotMore(d Promotion, cents int64) bool {
	if a, ok := d.(*AmountOff); ok && a != nil && a.Cents < 0 {
		return true
	}
	return cents < 0 || PriceAfter(d, cents) <= cents
}

func RuleNilPromotionKeeps(cents int64) bool {
	return PriceAfter(nil, cents) == cents
}

func RuleAmountOffExact(off, cents int64) bool {
	return off < 0 || cents < off || PriceAfter(&AmountOff{Cents: off}, cents) == cents-off
}

func RulePromotionLowers(d Promotion, cents int64) bool {
	return cents < 0 || PriceAfter(d, cents) <= cents
}

func RuleLabeledInRange(ds []Promotion) bool {
	n := Labeled(ds)
	return n >= 0 && n <= len(ds)
}
