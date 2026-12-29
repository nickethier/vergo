// Package times has functions about points in time, whose location has no model.
package times

import "time"

// Token was issued at a time and is good for a while.
type Token struct {
	Issued time.Time
	TTL    time.Duration
}

// Query is a token and the time of a request.
type Query struct {
	Now   time.Time
	Token Token
}

func Expired(q Query) bool       { return q.Now.Sub(q.Token.Issued) > q.Token.TTL }
func Left(q Query) time.Duration { return q.Token.Deadline().Sub(q.Now) }
func Unset(q Query) bool         { return q.Token.Issued.IsZero() }
func Order(q Query) int          { return q.Now.Compare(q.Token.Issued) }
func Same(q Query) bool          { return q.Now.Equal(q.Token.Issued) }

// Deadline returns a time, whose location the report lists as not modeled.
func (t Token) Deadline() time.Time { return t.Issued.Add(t.TTL) }

// Later keeps a time in a variable that a branch changes.
func Later(q Query) time.Time {
	t := q.Token.Issued
	if t.Before(q.Now) {
		t = q.Now
	}
	return t
}

// Extended returns a struct that holds a time.
func Extended(q Query) Token { q.Token.TTL += time.Hour; return q.Token }

// Periods counts how often the token could have been used up, at most three times.
func Periods(q Query) int {
	n, end := 0, q.Token.Issued
	for range 3 {
		if q.Now.After(end) {
			n++
			end = end.Add(q.Token.TTL)
		}
	}
	return n
}

// UTC and Stamp only choose a location.
func UTC(q Query) time.Time   { return q.Now.UTC() }
func Local(q Query) time.Time { return q.Now.Local() }
func Stamp(q Query) time.Time { return time.Unix(int64(q.Token.TTL), int64(q.Token.TTL)) }

// Now has a model for rules only, because it asks for the time.
func Now(q Query) bool { return time.Now().After(q.Now) }

// Renew stores a time in the struct that its caller holds.
func (q *Query) Renew() { q.Token.Issued = q.Now }

// Limiter allows a few calls, and one more after each interval.
type Limiter struct {
	Now, Last time.Time
	Every     time.Duration
	Tokens    int
}

// Allow panics if Every is zero.
func (l *Limiter) Allow() bool {
	if n := int(l.Now.Sub(l.Last) / l.Every); n > 0 {
		l.Tokens = min(l.Tokens+n, 5)
		l.Last = l.Now
	}
	if l.Tokens <= 0 {
		return false
	}
	l.Tokens--
	return true
}

// Meter keeps a sum, also if the division after it panics.
type Meter struct{ Sum, Count int }

func (m *Meter) Mean() int { m.Sum++; return m.Sum / m.Count }

// Reset sets a field without a model beside one that has one.
type Job struct {
	Runs int
	Done func()
	next *Job
}

func (j *Job) Reset()          { j.Runs, j.Done, j.next = 0, nil, nil }
func (j *Job) after(next *Job) { j.next = next; j.Runs++ }

// Chained gives a pointer to a function that only puts it into such a field.
func Chained(runs int) int {
	a, b := Job{Runs: runs}, Job{Runs: 1}
	b.after(nil)
	a.after(nil)
	return a.Runs + b.Runs
}

// Linked calls link with a job of its own.
func Linked(runs int) int { a, b := Job{}, Job{Runs: runs}; a.link(&b); return a.Runs }
