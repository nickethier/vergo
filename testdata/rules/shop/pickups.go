package shop

import (
	"slices"
	"time"
)

// Counter plans when customers pick up their orders.
type Counter struct {
	Name    string
	Pickups []time.Time
	Limit   int
}

// Book adds a pickup, as long as there is room for one more.
func (c *Counter) Book(at time.Time) bool {
	if len(c.Pickups) >= c.Limit {
		return false
	}
	c.Pickups = append(c.Pickups, at)
	return true
}

// Clear drops the pickups that are over.
func (c *Counter) Clear(now time.Time) {
	var left []time.Time
	for _, at := range c.Pickups {
		if at.After(now) {
			left = append(left, at)
		}
	}
	c.Pickups = left
}

// First returns the pickup that was booked first.
func (c Counter) First() (time.Time, bool) {
	if len(c.Pickups) == 0 {
		return time.Time{}, false
	}
	return c.Pickups[0], true
}

// PickupsInOrder reports whether no pickup is before the one in front of it.
func PickupsInOrder(pickups []time.Time) bool {
	return slices.IsSortedFunc(pickups, time.Time.Compare)
}

// HasPickup looks for a time in a list that is in order.
func HasPickup(pickups []time.Time, at time.Time) bool {
	_, found := slices.BinarySearchFunc(pickups, at, time.Time.Compare)
	return found
}

// LatePickups counts the pickups that nobody came for.
func LatePickups(pickups []time.Time, now time.Time) int {
	late := 0
	for _, at := range pickups {
		if at.Before(now) {
			late++
		}
	}
	return late
}

// PricesRise reports whether no price is lower than the one in front of it.
func PricesRise(prices []int) bool {
	for i := 1; i < len(prices); i++ {
		if prices[i] < prices[i-1] {
			return false
		}
	}
	return true
}
