package shop

func RuleSlipNoteInside(slip []byte, off int) bool {
	_, end, err := SlipNote(slip, off)
	return err != nil || off < end && end <= len(slip)
}

func RuleSlipItemsCounted(line string) bool {
	return CountItems(line) == len(ItemStarts(line))
}

func RuleSlipItemsFit(line string) bool {
	return CountItems(line) <= len(line)
}
