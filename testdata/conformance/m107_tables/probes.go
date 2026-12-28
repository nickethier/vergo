// Package tables looks things up in fixed tables and works on copies of maps.
package tables

import (
	"cmp"
	"maps"
	"slices"
	"sort"
)

type Role string

type State int

const (
	New State = iota
	Paid
	Shipped
)

var grants = map[Role][]string{"admin": {"read", "write"}, "viewer": {"read"}}

// Can looks for an action among those of a role.
func Can(role Role, action string) bool { return slices.Contains(grants[role], action) }

var next = map[State]map[State]bool{New: {Paid: true}, Paid: {Shipped: true}}

func Allowed(from, to State) bool { return next[from][to] }

type Step struct{ From, To State }

var fees = map[Step]int{{New, Paid}: 1, {Paid, Shipped}: 5}

func Fee(from, to State) (int, bool) {
	fee, ok := fees[Step{from, to}]
	return fee, ok
}

type Plan struct {
	Seats    int
	Features []string
}

var plans = map[string]Plan{"free": {1, nil}, "team": {10, []string{"sso", "audit"}}}

// Has reads two fields of a copy of an entry.
func Has(plan, feature string) (int, bool) {
	p, ok := plans[plan]
	if !ok {
		return 0, false
	}
	return p.Seats, slices.Contains(p.Features, feature)
}

var after = [...][]State{New: {Paid}, Paid: {Shipped}, Shipped: nil}

type Order struct{ State State }

func (o *Order) Move(to State) bool {
	if o.State < 0 || int(o.State) >= len(after) || !slices.Contains(after[o.State], to) {
		return false
	}
	o.State = to
	return true
}

// Overlay puts the settings of a user over the default ones.
func Overlay(defaults, settings map[string]string) map[string]string {
	out := make(map[string]string, len(defaults))
	maps.Copy(out, defaults)
	maps.Copy(out, settings)
	return out
}

// With clones a map before it changes it. The clone of a nil map is nil.
func With(m map[string]string, key, value string) map[string]string {
	out := maps.Clone(m)
	if out == nil {
		out = map[string]string{}
	}
	out[key] = value
	return out
}

func Without(m map[string]string, key string) map[string]string {
	out := maps.Clone(m)
	delete(out, key)
	return out
}

// Keys has one result for every order in which Go visits the map.
func Keys(m map[string]int) []string { return slices.Sorted(maps.Keys(m)) }

func KeysByHand(m map[string]int) []string {
	keys := make([]string, 0, len(m))
	for key := range m {
		keys = append(keys, key)
	}
	sort.Strings(keys)
	return keys
}

func Names(names []string) []string {
	seen := map[string]bool{}
	for _, name := range names {
		seen[name] = true
	}
	return slices.Sorted(maps.Keys(seen))
}

func Most(m map[string]int) int {
	most := 0
	for n := range maps.Values(m) {
		most = max(most, n)
	}
	return most
}

func Roles() []Role { return slices.Sorted(maps.Keys(grants)) }

// Generic functions can be the entry of a proof themselves.

func Page[T any](xs []T, page, size int) []T {
	if page < 0 || size < 1 || page > len(xs)/size {
		return nil
	}
	return xs[page*size : min((page+1)*size, len(xs))]
}

func SortedKeys[M ~map[K]V, K cmp.Ordered, V any](m M) []K { return slices.Sorted(maps.Keys(m)) }

// Floats has ties: 0 and -0, and two that are not numbers. So it visits the map
// in one order, as slices.Collect does.
func Floats(m map[string]float64) []float64 { return slices.Sorted(maps.Values(m)) }
