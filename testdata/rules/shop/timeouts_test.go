package shop

import "time"

func RuleHoldTimePositive(text string, otherwise time.Duration) bool {
	return otherwise <= 0 || HoldTimeOr(text, otherwise) > 0
}

func RuleBadHoldTimeIsZero(text string) bool {
	d, err := HoldTime(text)
	return err == nil || d == 0
}

func RuleHoldTimeReads(otherwise time.Duration) bool {
	return HoldTimeOr("1h30m", otherwise) == 90*time.Minute
}

func RuleHoldTimeNotNegative(text string) bool {
	d, _ := HoldTime(text)
	return d >= 0
}

func RuleHoldTimeHasEnd(text string) bool {
	d, _ := HoldTime(text)
	return d != 1<<63-1
}
