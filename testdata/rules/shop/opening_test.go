package shop

import "time"

func RuleClosedAllDay(o Opening, t time.Time) bool { return o.From != o.To || !o.Open(t) }

func RuleOpenAllDay(o Opening, t time.Time) bool { return o.From > 0 || o.To < 24 || o.Open(t) }

// RuleOpenOrClosed says that the shop is closed exactly while one with the opposite hours is open.
func RuleOpenOrClosed(o Opening, t time.Time) bool {
	night := Opening{Zone: o.Zone, From: o.To, To: o.From}
	return o.From == o.To || o.Open(t) != night.Open(t)
}

func RuleShopDateIsADate(o Opening, t time.Time) bool {
	_, month, day := o.Date(t)
	return month >= time.January && month <= time.December && day >= 1 && day <= 31
}

func RuleOpensInZone(o Opening, t time.Time) bool {
	return o.Zone == nil || o.Opens(t).Location() == o.Zone
}

// RuleShopDateIsUTC is wrong for a shop in another time zone.
func RuleShopDateIsUTC(o Opening, t time.Time) bool {
	_, _, day := o.Date(t)
	return day == t.UTC().Day()
}
