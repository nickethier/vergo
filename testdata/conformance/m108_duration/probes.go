// Package durations reads times such as "1h30m" with time.ParseDuration.
package durations

import "time"

// Parse returns the nanoseconds and whether s is a duration.
func Parse(s string) (int64, bool) {
	d, err := time.ParseDuration(s)
	return int64(d), err == nil
}

// Wait uses a default for a text that is no positive duration.
func Wait(s string, d time.Duration) time.Duration {
	v, err := time.ParseDuration(s)
	if err != nil || v <= 0 {
		return d
	}
	return v
}

// Later adds a constant duration.
func Later(n int64) (int64, bool) {
	d, err := time.ParseDuration("1h30m")
	return n + int64(d), err == nil
}

// Sooner subtracts a constant duration with a fraction.
func Sooner(n int64) (int64, bool) {
	d, err := time.ParseDuration("-1.5ms")
	return n + int64(d), err == nil
}
