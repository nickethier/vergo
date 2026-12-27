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

// Sum reads two durations.
func Sum(a, b string) (time.Duration, error) {
	x, err := time.ParseDuration(a)
	if err != nil {
		return 0, err
	}
	y, err := time.ParseDuration(b)
	return x + y, err
}

// Fixed reads a constant.
func Fixed(n int64) (int64, bool) {
	d, err := time.ParseDuration("1h30m")
	return n + int64(d), err == nil
}
