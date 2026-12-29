package shop

import (
	"errors"
	"fmt"
	"slices"
)

// ClockTime is a time of day, checked only when the shop makes its plan.
type ClockTime func() clockTime

type clockTime struct{ hours, minutes uint }

// At gives a time of day.
func At(hours, minutes uint) ClockTime {
	return func() clockTime { return clockTime{hours, minutes} }
}

// ClockTimes gives the times at which something runs every day.
type ClockTimes func() []ClockTime

// Daily needs at least one time.
func Daily(first ClockTime, more ...ClockTime) ClockTimes {
	return func() []ClockTime { return append([]ClockTime{first}, more...) }
}

var (
	ErrNoClockTime = errors.New("a time of day is missing")
	ErrClockTime   = errors.New("no clock shows this time")
)

// ShiftStarts returns the minutes of the day at which shifts start, in order.
func ShiftStarts(times ClockTimes) ([]int, error) {
	if times == nil {
		return nil, ErrNoClockTime
	}
	var starts []int
	for _, t := range times() {
		if t == nil {
			return nil, ErrNoClockTime
		}
		at := t()
		if at.hours > 23 || at.minutes > 59 {
			return nil, ErrClockTime
		}
		starts = append(starts, int(at.hours)*60+int(at.minutes))
	}
	slices.Sort(starts)
	return starts, nil
}

// ShiftCheck is one thing to look at before somebody gets a shift.
type ShiftCheck struct {
	Name string
	Run  func(Shift) error
}

// Shift is the work of one person on one day.
type Shift struct {
	Hours, Break, Age int
	Night             bool
}

// ShiftPolicy says what the shop allows.
type ShiftPolicy struct {
	MaxHours int
	Night    bool
}

// Checks lists what Review looks at, in this order.
func (p ShiftPolicy) Checks() []ShiftCheck {
	checks := []ShiftCheck{
		{"hours", func(s Shift) error {
			if s.Hours <= 0 || s.Hours > p.MaxHours {
				return fmt.Errorf("%d hours are not allowed", s.Hours)
			}
			return nil
		}},
		{"break", func(s Shift) error {
			if s.Hours > 6 && s.Break < 30 {
				return errors.New("the break is too short")
			}
			return nil
		}},
	}
	return append(checks, ShiftCheck{Name: "night", Run: func(s Shift) error {
		if s.Night && (!p.Night || s.Age < 18) {
			return errors.New("no night shift")
		}
		return nil
	}})
}

// Review returns the name of the first check that fails, or nothing.
func (p ShiftPolicy) Review(s Shift) string {
	for _, c := range p.Checks() {
		if c.Run(s) != nil {
			return c.Name
		}
	}
	return ""
}

func roundings(coins bool) []func(int) int {
	steps := []func(int) int{func(cents int) int { return max(cents, 0) }}
	if coins {
		steps = append(steps, func(cents int) int { return cents - cents%5 })
	}
	return steps
}

// RoundedWage rounds the way the shop pays: in cash without small coins.
func RoundedWage(cents int, cash bool) int {
	for _, step := range roundings(cash) {
		cents = step(cents)
	}
	return cents
}
