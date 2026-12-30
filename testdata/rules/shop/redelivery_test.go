package shop

func RuleRedeliveryPauseInRange(p RedeliveryPlan, failed int) bool {
	wait, err := RedeliveryPause(p, failed)
	return err != nil || p.Low <= wait && wait <= p.High
}

func RuleRedeliveryEnds(p RedeliveryPlan, failed int) bool {
	_, err := RedeliveryPause(p, failed)
	return failed < p.Most || err != nil
}

// False: two pauses are almost never the same.
func RuleRedeliverySamePause(p RedeliveryPlan) bool {
	a, _ := RedeliveryPause(p, 0)
	b, _ := RedeliveryPause(p, 0)
	return a == b
}

func RuleWinnerTakesPart(names []string) bool {
	i, ok := DrawWinner(names)
	return ok == (len(names) != 0) && (!ok || 0 <= i && i < len(names))
}

// False: another customer can win.
func RuleFirstWins(names []string) bool {
	i, ok := DrawWinner(names)
	return !ok || i == 0
}

func RuleSampleNoneOrAll(all bool) bool {
	if all {
		return IsSampled(1)
	}
	return !IsSampled(0)
}
