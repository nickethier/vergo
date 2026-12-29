package shop

import (
	"time"
)

// A nudge at a fixed interval goes out exactly one interval later.
func RuleSteadyNudgeWaits(s SteadyNudge, now time.Time) bool {
	r := &Nudge{lastSent: now}
	if err := s.setup(r, time.UTC, now); err != nil {
		return s.Every <= 0 || s.Limit <= 0
	}
	return s.Every > 0 && r.after(now, 0).Equal(now.Add(s.Every))
}

// A nudge that was never set up never goes out.
func RuleNudgeWithoutRhythmStays(sent, limit int, last time.Time) bool {
	r := &Nudge{sent: sent, limit: limit, lastSent: last}
	_, ok := r.Next()
	return !ok
}

// A nudge is not sent more often than its limit.
func RuleNudgeKeepsLimit(s SteadyNudge, sent int, now time.Time) bool {
	r := &Nudge{lastSent: now, sent: sent}
	if s.setup(r, time.UTC, now) != nil {
		return true
	}
	_, ok := r.Next()
	return !ok || sent < s.Limit
}

// The first wait of a slowing nudge is its shortest.
func RuleSlowingNudgeStarts(first, limit time.Duration, now time.Time) bool {
	r := &Nudge{lastSent: now}
	if (SlowingNudge{First: first, Limit: limit}).setup(r, time.UTC, now) != nil {
		return true
	}
	return r.after(now, 0).Equal(now.Add(first))
}

// False: the limit can be shorter than twice the first wait.
func RuleSlowingNudgeDoubles(first, limit time.Duration, now time.Time) bool {
	r := &Nudge{lastSent: now}
	if (SlowingNudge{First: first, Limit: limit}).setup(r, time.UTC, now) != nil {
		return true
	}
	return r.after(now, 1).Equal(now.Add(2 * first))
}

// Sending abroad never costs less.
func RuleAbroadCostsMore(grams int, express bool) bool {
	home, err := FreightCents(grams, false, express)
	if err != nil {
		return home == 0
	}
	abroad, err := FreightCents(grams, true, express)
	return err == nil && abroad > home
}

// Every weight that a parcel can have has a price.
func RuleFreightHasPrice(grams int, abroad, express bool) bool {
	cents, err := FreightCents(grams, abroad, express)
	return (err == nil) == (grams > 0 && grams <= 30_000) && (err != nil || cents >= 390)
}

// A new nudge goes out if its interval is positive.
func RuleNewNudgeGoesOut(every time.Duration, now time.Time) bool {
	r, err := StartNudge(nil, nil, "", every, false, now)
	if err != nil {
		return every <= 0
	}
	return every > 0 && r.sent == 0 && r.limit == 3
}
