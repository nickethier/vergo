package shop

import "strings"

func RulePackingListStarts(items []string) bool {
	return len(items) == 0 || strings.HasPrefix(PackingList(items), "- "+items[0])
}
func RulePackingListEnds(items []string) bool {
	list := PackingList(items)
	return len(items) == 0 || len(list) > 1<<20 || strings.HasSuffix(list, "\n")
}
func RulePackingListEmpty(items []string) bool {
	return (PackingList(items) == "") == (len(items) == 0)
}
func RuleShelfStartsWithName(name string, count int) bool {
	return strings.HasPrefix(ShelfLabel(name, count), name)
}
func RulePageAddressHasNoSpace(name string) bool {
	return len(name) > 1000 || !strings.Contains(PageAddress(name), " ")
}

// The lower case of some letters has another number of bytes.
func RulePageAddressLength(name string) bool {
	return len(name) > 1000 || len(PageAddress(name)) == len(name)
}

// Without a limit, an int may not hold the length of the text in lower case.
func RuleSearchWordsNotEmpty(query string) bool {
	if len(query) > 1000 {
		return true
	}
	for _, w := range SearchWords(query) {
		if w == "" {
			return false
		}
	}
	return true
}
func RuleTagLineOfTwo(a, b string) bool {
	return len(a) > 100 || len(b) > 100 || TagLine([]string{a, b}) == a+", "+b
}
func shortTags(tags []string) bool {
	for _, t := range tags {
		if len(t) > 100 {
			return false
		}
	}
	return len(tags) <= 100
}
func RuleTagLineStarts(tags []string) bool {
	return !shortTags(tags) || len(tags) == 0 || strings.HasPrefix(TagLine(tags), tags[0])
}
func RuleEngravingAtMostBytes(text string) bool { return Engraving(text) <= len(text) }
func RuleEngravingEmpty(text string) bool {
	return (Engraving(text) == 0) == (text == "")
}
func RuleStarsLength(n int) bool { return n < 0 || n > 5 || len(Stars(n)) == n }
