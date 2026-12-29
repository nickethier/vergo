package shop

import "time"

// InvoiceDue returns the first moment of the day on which an invoice is due.
func InvoiceDue(year int, month time.Month, day int) time.Time {
	return time.Date(year, month, day, 0, 0, 0, 0, time.UTC)
}

// StartOfDay returns the first moment of the day of t in UTC.
func StartOfDay(t time.Time) time.Time {
	t = t.UTC()
	return time.Date(t.Year(), t.Month(), t.Day(), 0, 0, 0, 0, time.UTC)
}

// DaysInMonth uses that day 0 of a month is the last day of the month before.
func DaysInMonth(year int, month time.Month) int {
	return time.Date(year, month+1, 0, 0, 0, 0, 0, time.UTC).Day()
}

// Weekend reports whether the shop is closed on the day of t.
func Weekend(t time.Time) bool {
	day := t.UTC().Weekday()
	return day == time.Saturday || day == time.Sunday
}

// ShipDay returns the next day after t on which the shop is open.
func ShipDay(t time.Time) time.Time {
	t = t.UTC().AddDate(0, 0, 1)
	switch t.Weekday() {
	case time.Saturday:
		return t.AddDate(0, 0, 2)
	case time.Sunday:
		return t.AddDate(0, 0, 1)
	}
	return t
}

// NextInvoice returns the date of the next monthly invoice.
func NextInvoice(t time.Time) time.Time { return t.UTC().AddDate(0, 1, 0) }
