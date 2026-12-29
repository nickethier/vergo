package shop

import "time"

func RulePickupsLeftAreLater(c Counter, now time.Time, i int) bool {
	c.Clear(now)
	return i < 0 || i >= len(c.Pickups) || c.Pickups[i].After(now)
}

func RulePickupsHaveLimit(c Counter, at time.Time) bool {
	full := len(c.Pickups) >= c.Limit
	return c.Book(at) != full
}

func RuleFirstPickupKnown(c Counter) bool {
	at, ok := c.First()
	return ok || at.IsZero()
}

func RulePickupOrder(pickups []time.Time, i int) bool {
	return !PickupsInOrder(pickups) || i < 1 || i >= len(pickups) || !pickups[i].Before(pickups[i-1])
}

func RulePickupFoundInList(pickups []time.Time, at time.Time) bool {
	return !HasPickup(pickups, at) || len(pickups) > 0
}

func RulePickupsAllFound(pickups []time.Time, i int) bool {
	return !PickupsInOrder(pickups) || i < 0 || i >= len(pickups) || HasPickup(pickups, pickups[i])
}

func RuleLatePickupsFit(pickups []time.Time, now time.Time) bool {
	late := LatePickups(pickups, now)
	return late >= 0 && late <= len(pickups)
}

func RulePricesRise(prices []int, i int) bool {
	return !PricesRise(prices) || i < 1 || i >= len(prices) || prices[i-1] <= prices[i]
}

func RulePricesRiseStrictly(prices []int, i int) bool {
	return !PricesRise(prices) || i < 1 || i >= len(prices) || prices[i-1] < prices[i]
}
