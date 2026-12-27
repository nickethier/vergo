package shop

import (
	"maps"
	"slices"
)

// The desk of the shop looks things up in fixed tables, puts settings over the
// default ones and lists the keys of a map in order.

type Duty string

type Shipment int

const (
	Packed Shipment = iota
	Sent
	Delivered
)

var duties = map[Duty][]string{
	"clerk":   {"sell"},
	"manager": {"sell", "refund", "close"},
}

func MayDo(d Duty, action string) bool { return slices.Contains(duties[d], action) }

var nextShipment = map[Shipment][]Shipment{Packed: {Sent}, Sent: {Delivered}}

type Consignment struct {
	Stage Shipment
	Moves int
}

func (c *Consignment) Advance(to Shipment) bool {
	if !slices.Contains(nextShipment[c.Stage], to) {
		return false
	}
	c.Stage = to
	c.Moves++
	return true
}

type Route struct{ From, To string }

var tariffs = map[Route]int{{"north", "south"}: 7, {"south", "north"}: 9}

func Tariff(from, to string) (int, bool) {
	cost, ok := tariffs[Route{from, to}]
	return cost, ok
}

type Package struct {
	Seats  int
	Extras []string
}

var packages = map[string]Package{"small": {1, nil}, "large": {20, []string{"phone", "print"}}}

func ExtraSeats(name, extra string) int {
	p := packages[name]
	if !slices.Contains(p.Extras, extra) {
		return 0
	}
	return p.Seats
}

var defaultSettings = map[string]string{"theme": "light", "lang": "en"}

func Preferences(user map[string]string) map[string]string {
	out := maps.Clone(defaultSettings)
	maps.Copy(out, user)
	return out
}

func Override(a, b map[string]string) map[string]string {
	out := maps.Clone(a)
	if out == nil {
		out = map[string]string{}
	}
	for k, v := range b {
		out[k] = v
	}
	return out
}

func WithoutSetting(settings map[string]string, name string) map[string]string {
	out := maps.Clone(settings)
	delete(out, name)
	return out
}

func StockNames(stock map[string]int) []string { return slices.Sorted(maps.Keys(stock)) }

func Sheet[T any](xs []T, number, size int) []T {
	if number < 1 || size < 1 || number-1 > len(xs)/size {
		return nil
	}
	start := (number - 1) * size
	return xs[start:min(start+size, len(xs))]
}
