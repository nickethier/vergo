package shop

import "slices"

func RuleDeliveryDaysSorted(days []int, day int) bool {
	return slices.IsSorted(addDeliveryDay(days, day))
}

func RuleDeliveryDayAdded(days []int, day int) bool {
	return slices.Contains(addDeliveryDay(days, day), day)
}

func RuleOpeningDaysInMonth(first, fromEnd, last int) bool {
	if first < 1 || first > last || last > 31 {
		return true
	}
	for _, d := range openingDays(first, fromEnd, last) {
		if d < 1 || d > last {
			return false
		}
	}
	return true
}

func RuleRotaInOrder(a, b rotaShift, limit int) bool {
	r := rotaOf(a, b, limit)
	return len(r) == 2 && r[0].start <= r[1].start && r[0].hours <= limit && r[1].hours <= limit
}

func RuleRotaKeepsHours(a, b rotaShift, limit int) bool {
	r := rotaOf(a, b, limit)
	return r[0].hours == a.hours || r[0].hours == b.hours
}

func RuleInsertedNameFound(a, b, name string, second bool) bool {
	at := 0
	if second {
		at = 1
	}
	names := insertName([]string{a, b}, at, name)
	return len(names) == 3 && names[at] == name && names[2] == b
}

func RuleInsertKeepsLength(names []string, name string) bool {
	return len(insertName(slices.Clone(names), 0, name)) == len(names)+1
}

func RuleRenameLeavesOld(names []string, at int, name string) bool {
	before := slices.Clone(names)
	renameAt(names, at, name)
	return slices.Equal(names, before)
}

func RuleRenameKeepsLength(names []string, at int, name string) bool {
	return len(renameAt(names, at, name)) == len(names)
}

func RuleOwnerStaysFirst(names []string) bool {
	return len(names) == 0 || ownersFirst(names)[0] == names[0]
}

func RuleRotaKeyJoins(prefix, id string) bool {
	return string(rotaKey(prefix, []byte(id))) == prefix+id
}
