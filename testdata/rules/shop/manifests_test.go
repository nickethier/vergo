package shop

func RuleHeaderFields(version, size uint8, express bool, note []byte) bool {
	flag := byte(0)
	if express {
		flag = 1
	}
	h, err := ParseHeader(append([]byte{version, flag, 0, size}, note...))
	if version == 0 {
		return err != nil
	}
	return err == nil && h == ManifestHeader{version, express, uint16(size)}
}

func RuleHeaderShort(a, b, c byte) bool {
	_, err := ParseHeader([]byte{a, b, c})
	return err != nil
}

func RuleNoteWithinLimit(data []byte, limit uint8) bool {
	note, err := ReadNote(data, limit)
	return err == nil && len(note) <= int(limit)
}

// Wrong: a file can end before the limit.
func RuleNoteFillsLimit(data []byte, limit uint8) bool {
	note, _ := ReadNote(data, limit)
	return len(note) == int(limit)
}

func RuleFirstWeightReadsFour(data []byte) bool {
	_, rest, err := FirstWeight(data)
	return err != nil || rest == len(data)-4
}

func RuleManifestNoteSize(data []byte) bool {
	m, err := ParseManifest(data)
	return err != nil || len(m.Note) == int(m.Header.NoteSize)
}

func RuleManifestLeavesLittle(data []byte) bool {
	m, err := ParseManifest(data)
	return err != nil || m.Rest < 4 && m.Heavy <= m.Parcels
}

func RuleStampsInOrder(depot, shift byte) bool {
	a, b, err := FirstStamps([]byte{depot, shift})
	return a == depot && b == shift && err == nil
}

func RuleStampsMissing(depot byte) bool {
	a, b, err := FirstStamps([]byte{depot})
	return a == depot && b == 0 && err != nil
}

func RulePackedNames(from, to []byte) bool {
	b, texts := PackNames(from, to)
	return texts == 2 && len(b) == len(from)+len(to)+2
}

func RulePackedWeightReadsBack(mark byte, grams uint32) bool {
	b := PackWeight(mark, grams)
	w, rest, err := FirstWeight(b[1:])
	return b[0] == mark && w == grams && rest == 0 && err == nil
}
