package shop

import (
	"slices"
	"time"
)

// Lineup holds the delivery times of a day in order, without doubles.
type Lineup struct {
	Times []time.Time
}

// Add puts t where it belongs, unless it is there.
func (l *Lineup) Add(t time.Time) {
	i, found := slices.BinarySearchFunc(l.Times, t, time.Time.Compare)
	if !found {
		l.Times = slices.Insert(l.Times, i, t)
	}
}

// Moved returns ids with id at position at.
func Moved(ids []int, at, id int) []int { return slices.Insert(slices.Clone(ids), at, id) }

// OncePerMoment leaves out a time that is equal to the one before it.
func OncePerMoment(times []time.Time) []time.Time {
	return slices.CompactFunc(slices.Clone(times), time.Time.Equal)
}
