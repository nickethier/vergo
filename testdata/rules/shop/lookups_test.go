package shop

import "bytes"

func RuleQueryWordsUseful(query string, i int) bool {
	words := QueryWords(query)
	return i < 0 || i >= len(words) || words[i] != "" && !fillers[words[i]]
}

func RuleQueryWordsNotShort(query string, i int) bool {
	words := QueryWords(query)
	return i < 0 || i >= len(words) || len(words[i]) > 1
}

func RuleIndexFieldsNotEmpty(line string, i int) bool {
	fields := IndexFields(line)
	return i < 0 || i >= len(fields) || fields[i] != ""
}

func RuleShelfSlotsDiffer(a, b int32) bool {
	return a == b || ShelfSlot(a) != ShelfSlot(b)
}

func RuleMissingCountMarked(data []byte) bool {
	_, missing, err := ReadCount(bytes.NewReader(data))
	return err != nil || !missing || len(data) > 0 && data[0] == 0x80
}

func RuleCountNeedsData(data []byte) bool {
	_, _, err := ReadCount(bytes.NewReader(data))
	return len(data) > 0 || err != nil
}
