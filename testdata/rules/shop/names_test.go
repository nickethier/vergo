package shop

func RuleByFamilySorted(contacts []Contact, i int) bool {
	out := ByFamily(contacts)
	return i <= 0 || i >= len(out) || out[i-1].Family <= out[i].Family
}

func RuleByFamilyTies(contacts []Contact, i int) bool {
	out := ByFamily(contacts)
	return i <= 0 || i >= len(out) || out[i-1].Family != out[i].Family || out[i-1].Given <= out[i].Given
}

func RuleCompareContactsOpposite(a, b Contact) bool {
	return CompareContacts(a, b) == -CompareContacts(b, a)
}

func RuleCompareContactsSame(a, b Contact) bool { return (CompareContacts(a, b) == 0) == (a == b) }
