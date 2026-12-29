package shop

import "time"

// Go's calendar overflows about 292 billion years from now.
func ruleEra(t time.Time) bool {
	year := t.UTC().Year()
	return year > 0 && year < 10000
}

func RuleInvoiceDueKeepsDate(year int, month, day uint8) bool {
	if year < 1 || year > 9999 || month < 1 || month > 12 || day < 1 || day > 28 {
		return true
	}
	due := InvoiceDue(year, time.Month(month), int(day))
	return due.Year() == year && due.Month() == time.Month(month) && due.Day() == int(day)
}

func RuleDayStartsWithin(t time.Time) bool {
	since := t.UTC().Sub(StartOfDay(t))
	return !ruleEra(t) || since >= 0 && since < 24*time.Hour
}

func RuleDaysInMonth(year int, month uint8) bool {
	if year < 1 || year > 9999 || month < 1 || month > 12 {
		return true
	}
	days := DaysInMonth(year, time.Month(month))
	return days >= 28 && days <= 31
}

func RuleShipsOnOpenDay(t time.Time) bool { return !ruleEra(t) || !Weekend(ShipDay(t)) }

func RuleShipsLater(t time.Time) bool { return !ruleEra(t) || ShipDay(t).After(t.UTC()) }

func RuleInvoiceSameDay(t time.Time) bool {
	return !ruleEra(t) || NextInvoice(t).Day() == t.UTC().Day()
}
