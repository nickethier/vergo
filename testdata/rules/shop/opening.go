package shop

import "time"

// Opening says when a shop is open, on the clocks of its time zone.
type Opening struct {
	Zone     *time.Location // nil means UTC
	From, To int            // hours; a shop with From > To is open past midnight
}

// Open reports whether the shop is open at t.
func (o Opening) Open(t time.Time) bool {
	hour := o.local(t).Hour()
	if o.From <= o.To {
		return hour >= o.From && hour < o.To
	}
	return hour >= o.From || hour < o.To
}

// Date returns the date in the shop at t.
func (o Opening) Date(t time.Time) (int, time.Month, int) { return o.local(t).Date() }

// Opens returns when the shop opens on the day of t.
func (o Opening) Opens(t time.Time) time.Time {
	t = o.local(t)
	return time.Date(t.Year(), t.Month(), t.Day(), o.From, 0, 0, 0, t.Location())
}

func (o Opening) local(t time.Time) time.Time {
	if o.Zone == nil {
		return t.UTC()
	}
	return t.In(o.Zone)
}
