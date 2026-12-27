package shop

import "time"

// HoldTime reads how long a basket keeps its goods, such as "1h30m".
func HoldTime(text string) (time.Duration, error) { return time.ParseDuration(text) }

// HoldTimeOr uses a default for a text that is no positive duration.
func HoldTimeOr(text string, otherwise time.Duration) time.Duration {
	d, err := HoldTime(text)
	if err != nil || d <= 0 {
		return otherwise
	}
	return d
}
