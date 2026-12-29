package shop

func RuleSlipNoteInside(slip []byte, off int) bool {
	_, end, err := SlipNote(slip, off)
	return err != nil || off < end && end <= len(slip)
}

func RuleSlipNoteShort(slip []byte, off int) bool {
	note, _, _ := SlipNote(slip, off)
	return len(note) < 255
}

func RuleSlipItemsCounted(line string) bool {
	return CountItems(line) == len(ItemStarts(line))
}
