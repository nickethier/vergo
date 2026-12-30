package shop

func RuleShiftStartInRange(hours, minutes uint) bool {
	starts, err := ShiftStarts(Daily(At(hours, minutes)))
	if hours > 23 || minutes > 59 {
		return err != nil && starts == nil
	}
	return err == nil && len(starts) == 1 && starts[0] == int(hours)*60+int(minutes)
}

func RuleShiftStartsInOrder(a, b, c, d uint) bool {
	starts, err := ShiftStarts(Daily(At(a, b), At(c, d)))
	return err != nil || len(starts) == 2 && starts[0] <= starts[1]
}

func RuleShiftStartsDiffer(a, b, c, d uint) bool {
	starts, err := ShiftStarts(Daily(At(a, b), At(c, d)))
	return err != nil || starts[0] != starts[1]
}

func RuleShiftStartMissing(hours uint) bool {
	_, err := ShiftStarts(Daily(At(hours, 0), nil))
	return err != nil
}

func RuleNoNightForMinors(p ShiftPolicy, s Shift) bool {
	return p.Review(s) != "" || !s.Night || s.Age >= 18
}

func RuleShiftBreakChecked(p ShiftPolicy, s Shift) bool {
	return p.Review(s) != "break" || s.Hours > 6
}

func RuleCashWageRounded(cents int) bool {
	got := RoundedWage(cents, true)
	return got%5 == 0 && got <= max(cents, 0)
}
