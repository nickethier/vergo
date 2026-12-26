package shop

import "time"

// A pass works from the moment it is issued.
func RuleNewPassValid(now time.Time, ttl time.Duration) bool {
	if ttl <= 0 || now.IsZero() {
		return true
	}
	return NewPass(now, ttl).Valid(now)
}

func RuleBlankPassInvalid(now time.Time, ttl time.Duration) bool {
	return !Pass{TTL: ttl}.Valid(now)
}

// This is wrong for a time before the pass was issued.
func RulePassAgeNotNegative(p Pass, now time.Time) bool { return p.Age(now) >= 0 }

func RuleRenewStartsNow(p Pass, now time.Time) bool {
	ttl := p.TTL
	p.Renew(now)
	return p.Issued.Equal(now) && p.TTL == ttl
}

// A late message about an old visit does not undo a newer one.
func RuleVisitKeepsLatest(p Pass, now time.Time) bool {
	seen := p.Seen
	p.Visit(now)
	return !p.Seen.Before(seen) && !p.Seen.Before(now)
}

func RuleLatestEitherOrder(a, b time.Time) bool { return Latest(a, b).Equal(Latest(b, a)) }

func RuleValidPassesFit(passes []Pass, now time.Time) bool {
	return ValidPasses(passes, now) <= len(passes)
}

// A reminder that is not due yet stays as it is.
func RuleEarlyPollChangesNothing(r Reminder, now time.Time) bool {
	if !now.Before(r.Due) {
		return true
	}
	due, sent := r.Due, r.Sent
	return !r.Poll(now) && r.Sent == sent && r.Due.Equal(due)
}

// This is wrong for an interval that is negative or zero.
func RuleReminderSentOnce(r Reminder, now time.Time) bool {
	r.Poll(now)
	return !r.Poll(now)
}

func RuleThrottleKeepsMax(t Throttle, now time.Time) bool {
	if t.Every <= 0 || t.Left > t.Max {
		return true
	}
	t.Allow(now)
	return t.Left <= t.Max
}

// No request passes while nothing is left and the interval is not over.
func RuleThrottleWaits(t Throttle, now time.Time) bool {
	if t.Left > 0 || now.Sub(t.Last) >= t.Every {
		return true
	}
	if t.Every <= 0 {
		return true
	}
	return !t.Allow(now)
}
