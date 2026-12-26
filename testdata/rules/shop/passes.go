package shop

import "time"

// Pass lets a customer in for a while after it was issued.
type Pass struct {
	Issued time.Time
	Seen   time.Time // the last visit
	TTL    time.Duration
}

func NewPass(now time.Time, ttl time.Duration) Pass {
	return Pass{Issued: now, Seen: now, TTL: ttl}
}

// Age is negative before the pass was issued.
func (p Pass) Age(now time.Time) time.Duration { return now.Sub(p.Issued) }

// Valid says if the pass opens the door now. A pass that nobody issued never does.
func (p Pass) Valid(now time.Time) bool {
	return !p.Issued.IsZero() && p.Age(now) < p.TTL
}

// Visit remembers the latest visit. Visits can arrive out of order.
func (p *Pass) Visit(now time.Time) {
	if now.After(p.Seen) {
		p.Seen = now
	}
}

// Renew starts the pass again.
func (p *Pass) Renew(now time.Time) {
	p.Issued = now
	p.Visit(now)
}

// Latest returns the later of two times.
func Latest(a, b time.Time) time.Time {
	if a.After(b) {
		return a
	}
	return b
}

// ValidPasses counts the passes that open the door now.
func ValidPasses(passes []Pass, now time.Time) int {
	n := 0
	for _, p := range passes {
		if p.Valid(now) {
			n++
		}
	}
	return n
}

// Reminder is sent once in every interval.
type Reminder struct {
	Due   time.Time
	Every time.Duration
	Sent  int
}

// Poll says if the reminder has to be sent now, and plans the next one.
func (r *Reminder) Poll(now time.Time) bool {
	if now.Before(r.Due) {
		return false
	}
	r.Due = now.Add(r.Every)
	r.Sent++
	return true
}

// Throttle allows a few requests at once, and one more after each interval.
type Throttle struct {
	Last  time.Time
	Every time.Duration
	Left  int
	Max   int
}

func (t *Throttle) Allow(now time.Time) bool {
	if n := now.Sub(t.Last) / t.Every; n > 0 {
		t.Left = min(t.Left+int(n), t.Max)
		t.Last = now
	}
	if t.Left <= 0 {
		return false
	}
	t.Left--
	return true
}
