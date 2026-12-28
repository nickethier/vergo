package shop

import (
	"context"
)

func RuleVanRefusesSecondBundle(to string, grams, again int) bool {
	v := NewVan(context.Background(), nil, 500, func(Bundle) { println(to) })
	if v.Load(Bundle{To: to, Grams: grams, Label: grams}) != nil {
		return true
	}
	return v.Load(Bundle{To: to, Grams: again}) == ErrBundleTwice
}

func RuleVanKeepsLimit(to string, grams, limit int) bool {
	v := NewVan(nil, nil, limit, nil)
	if v.Load(Bundle{To: to, Grams: grams}) != nil {
		return grams > limit && v.grams == 0
	}
	return grams <= limit && v.grams == grams
}

// A bundle cannot weigh less than nothing, but Load does not check that.
func RuleVanWeightNotNegative(to string, grams int) bool {
	v := NewVan(nil, nil, 500, nil)
	return v.Load(Bundle{To: to, Grams: grams}) != nil || v.grams >= 0
}

func RuleVanQueueInOrder(a, b Bundle) bool {
	v := NewVan(nil, nil, 500, nil)
	v.Queue(a)
	v.Queue(b)
	return len(v.order) == 2 && v.order[0].To == a.To && v.order[1].Grams == b.Grams
}

func RuleTripStopsInRange(n int) bool {
	r := NewTrip(WithStops(n), WithLog(nil), TripOption{})
	return r.Stops >= 1 && r.Stops <= 200 && r.Tolls
}

func RuleTripLastOptionWins(a, b int) bool {
	return NewTrip(WithStops(a), WithoutTolls(), WithStops(b)).Stops == NewTrip(WithStops(b)).Stops
}
