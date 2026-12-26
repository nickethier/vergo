package durations

import "time"

// Text writes into an array that another function gets a pointer to.
func Text(d time.Duration) string { return d.String() }

// Day reads a date.
func Day(s string) (time.Time, error) { return time.Parse("2006-01-02", s) }
