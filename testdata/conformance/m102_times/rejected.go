package times

import "time"

// The model cannot tell two times apart that differ only in their location.
func Identical(q Query) bool    { return q.Now == q.Token.Issued }
func Year(q Query) int          { return q.Now.Year() }
func In(q Query) time.Time      { return q.Now.In(time.UTC) }
func IsUTC(q Query) bool        { return q.Now.Location() == time.UTC }
func Now(q Query) bool          { return time.Now().After(q.Now) }
func Rounded(q Query) time.Time { return q.Now.Round(q.Token.TTL) }

// The next job is read after a function sets it.
func (j *Job) Follow() bool { j.after(nil); return j.next == nil }

// link keeps the pointer, but also reads it.
func (j *Job) link(next *Job) { j.next = next; j.Runs = next.Runs }
func Linked(runs int) int     { a, b := Job{}, Job{Runs: runs}; a.link(&b); return a.Runs }
