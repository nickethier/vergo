package shop

import "strings"

func RuleOweTwiceOneEntry(customer string, a, b int) bool {
	var l Ledger
	first, second := l.Owe(customer, a), l.Owe(customer, b)
	return first == nil && second == nil && len(l.entries) == 1
}

func RuleOweKeepsAmounts(customer string, a, b int) bool {
	var l Ledger
	if l.Owe(customer, a) != nil || l.Owe(customer, b) != nil {
		return false
	}
	got := l.entries[0].Amounts
	return len(got) == 2 && got[0] == a && got[1] == b
}

func RuleClosedEntryRefuses(customer string, a, b int) bool {
	var l Ledger
	l.Owe(customer, a)
	return l.Close(customer, "paid") && l.Owe(customer, b) == ErrClosedEntry && l.rejected == 1
}

func RuleCloseAddsNote(customer, note string) bool {
	l := Ledger{entries: []Entry{{Customer: customer}}}
	return l.Close(customer, note) && !l.Close(customer, note) && len(l.entries[0].Notes) == 1
}

// A customer who is not in the ledger cannot close anything.
func RuleCloseAlwaysWorks(customer, other string) bool {
	l := Ledger{entries: []Entry{{Customer: customer}}}
	return l.Close(other, "paid")
}

func RuleSettleCounts(a, b Entry) bool {
	l := Ledger{entries: []Entry{a, b}}
	settled := l.Settle()
	return settled+len(l.entries) == 2
}

func RuleSettleKeepsOpen(a, b Entry) bool {
	l := Ledger{entries: []Entry{a, b}}
	l.Settle()
	for _, e := range l.entries {
		if e.Closed {
			return false
		}
	}
	return true
}

func RuleTermsHaveADay(name string, days, limit int) bool {
	t := NewTerms(name, days, limit)
	return t.Days >= 1 && t.Limit > 0
}

func RuleHiddenCard(card string) bool { return strings.HasPrefix(HideCard(card), "****") }

func RuleSlotLength(n uint16) bool { return len(Slot(n)) == 4 }

func RuleTotalStart(cents int64) bool { return strings.HasPrefix(TotalLine(cents), "total ") }

func RuleVisitCounted(day uint) bool {
	var v Visits
	v.Add(day)
	return v.days[day%7] == 1 && v.all == 1
}

func RuleTwoVisits(a, b uint) bool {
	var v Visits
	v.Add(a)
	v.Add(b)
	return v.all == 2 && v.days[a%7] >= 1
}

func RuleDropBelowKeepsLarge(e *Entry, limit, i int) bool {
	if e == nil {
		return true
	}
	e.DropBelow(limit)
	return i < 0 || i >= len(e.Amounts) || e.Amounts[i] >= limit
}

func RuleLoudLength(code string) bool { return len(Loud(code)) == len(code) }

func RuleLoudHasNoSmallLetter(code string, i int) bool {
	loud := Loud(code)
	return i < 0 || i >= len(loud) || loud[i] < 'a' || loud[i] > 'z'
}
