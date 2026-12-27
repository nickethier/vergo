package main

import "testing"

// time.ParseDuration has nested loops, a floating-point fraction and an error
// message that quotes its input. The message needs a string shorter than the
// largest one that Go could address, so most of these rules assume that.
const durationSource = `package pay

import "time"

func ParseTTL(text string) (time.Duration, error) { return time.ParseDuration(text) }

func TTLOr(text string, otherwise time.Duration) time.Duration {
	d, err := time.ParseDuration(text)
	if err != nil || d <= 0 {
		return otherwise
	}
	return d
}
`

const durationTests = `package pay

import "time"

func RuleTTLPositiveNoLimit(text string, d time.Duration) bool { return d <= 0 || TTLOr(text, d) > 0 }

func RuleBadTTLNoLimit(text string) bool {
	d, err := ParseTTL(text)
	return err == nil || d == 0
}

func RuleConstantTTL(n int) bool {
	d, err := ParseTTL("1h30m")
	return err == nil && d == 90*time.Minute
}

func RuleFalseConstantTTL(n int) bool {
	d, _ := ParseTTL("1h30m")
	return d == 91*time.Minute
}

// Only a few texts, such as 2562047h47m16.854775807s, give the longest duration.
func RuleFalseLongest(text string) bool {
	d, _ := ParseTTL(text)
	return d != 1<<63-1
}

// Only -9223372036854775808ns and its other spellings give the shortest one.
func RuleFalseShortest(text string) bool {
	d, _ := ParseTTL(text)
	return d != -1<<63
}
`

func TestDurationRules(t *testing.T) {
	proveRules(t, durationSource, durationTests, 6)
}
