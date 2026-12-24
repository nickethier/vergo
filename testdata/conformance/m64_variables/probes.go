// Package variables reads package variables that only their declarations set.
package variables

import (
	"errors"
	"time"

	"example.org/vergo/conformance/m64/remote"
)

type Plan struct {
	Name  string
	Seats int
	Trial bool
}

var plans = map[string]Plan{
	"free": {Name: "Free", Seats: 1, Trial: true},
	"team": {Name: "Team", Seats: 25},
	"":     {Seats: 3},
}

// Find returns the zero Plan for an unknown name.
func Find(name string) (Plan, bool) {
	p, ok := plans[name]
	return p, ok
}

var ErrUnknown = errors.New("unknown plan")

// Seats reads the map twice and an error variable.
func Seats(name string) (int, error) {
	if _, ok := plans[name]; !ok {
		return 0, ErrUnknown
	}
	return plans[name].Seats, nil
}

type Level int8

var levels = map[Level]string{-1: "debug", 0: "info", 1: "warn"}

// String takes a map key of a named type.
func (l Level) String() string { return levels[l] }

// Shift computes the key, and the sum can wrap.
func (l Level) Shift(by Level) string { return levels[l+by] }

var weekdays = []string{"Mon", "Tue", "Wed", "", "Fri"}

// Weekday panics outside the slice.
func Weekday(i int) string { return weekdays[i] }

// Weekdays compares and measures the slice itself.
func Weekdays(i uint8) (string, int, bool) {
	return weekdays[i], len(weekdays), weekdays == nil
}

var fees = [...]uint16{100, 65535, 3: 7}

// Fee reads an array of numbers, some of them left out.
func Fee(i int) uint16 { return fees[i] }

// All of these are read as constants.
var (
	timeout  = 5 * time.Second
	fallback = Plan{Name: "None", Seats: -1}
	verbose  bool
	offsets  = struct {
		At [2]int64
		By int32
	}{At: [2]int64{1: -9}, By: 4}
)

func Settings(d time.Duration) (bool, string, int, bool, int64, int32) {
	return d < timeout, fallback.Name, fallback.Seats, verbose, offsets.At[1], offsets.By
}

var aliases = map[string][]string{"team": {"group", "crew"}, "free": {}, "old": nil}

// Aliases tells an empty slice from a missing one.
func Aliases(name string) (int, bool) { return len(aliases[name]), aliases[name] == nil }

var codes = []string{"EUR", "USD", "GBP"}

// Known loops over a slice.
func Known(code string) bool {
	for _, c := range codes {
		if c == code {
			return true
		}
	}
	return false
}

var tiers = []Plan{{"a", 1, true}, {"b", 20, false}, {"c", 300, true}}

// Capacity adds up a field of the elements.
func Capacity(least int) int {
	total := 0
	for i := range tiers {
		if tiers[i].Seats >= least {
			total += tiers[i].Seats
		}
	}
	return total
}

var defaults Plan
var overrides map[string]int

// Unset reads variables that nothing ever sets.
func Unset(name string) (string, bool, int, bool) {
	n, ok := overrides[name]
	return defaults.Name, overrides == nil, n, ok
}

// Remote reads a map through a function of another package.
func Remote(code int) string { return remote.Text(code) }
