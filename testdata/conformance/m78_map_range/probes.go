// Package visits has functions that loop over a map from their caller.
package visits

// Total gives the same result for every order.
func Total(m map[string]int) int {
	total := 0
	for _, n := range m {
		total += n
	}
	return total
}

// Max keeps the largest element.
func Max(m map[string]uint8) uint8 {
	var most uint8
	for _, n := range m {
		most = max(most, n)
	}
	return most
}

// AllPositive stops at an element that is not positive.
func AllPositive(m map[int16]int) bool {
	for _, n := range m {
		if n <= 0 {
			return false
		}
	}
	return true
}

// Empty never makes a second visit.
func Empty(m map[string]bool) bool {
	for range m {
		return false
	}
	return true
}

type Set map[string]struct{}

// Names lists the keys in whatever order Go picks.
func (s Set) Names() []string {
	var names []string
	for name := range s {
		names = append(names, name)
	}
	return names
}

// Some lists at most n keys.
func Some(m map[uint8]bool, n int) []uint8 {
	var keys []uint8
	for k, on := range m {
		if len(keys) >= n {
			break
		}
		if !on {
			continue
		}
		keys = append(keys, k)
	}
	return keys
}

// SameKeys goes over two maps, each of them once.
func SameKeys(a, b map[string]int) bool {
	for k := range a {
		if _, ok := b[k]; !ok {
			return false
		}
	}
	for k := range b {
		if _, ok := a[k]; !ok {
			return false
		}
	}
	return true
}

type Plan struct {
	Name  string
	Seats int
}

// Smallest depends on the order if two plans have the same number of seats.
func Smallest(plans map[int]Plan, atLeast int) (string, bool) {
	name, seats, found := "", 0, false
	for _, p := range plans {
		if p.Seats >= atLeast && (!found || p.Seats < seats) {
			name, seats, found = p.Name, p.Seats, true
		}
	}
	return name, found
}

// Unknown has a second loop inside, over a slice.
func Unknown(used map[string]bool, known []string) int {
	missing := 0
	for name := range used {
		found := false
		for _, k := range known {
			if k == name {
				found = true
			}
		}
		if !found {
			missing++
		}
	}
	return missing
}

// Weight passes its map as another type.
func (s Set) Weight() int { return weight(s) }

func weight(m map[string]struct{}) int {
	n := 0
	for name := range m {
		n += len(name)
	}
	return n
}

// Mean calls a function with a loop.
func Mean(m map[string]int) int {
	if len(m) == 0 {
		return 0
	}
	return Total(m) / len(m)
}

// Either has two loops over the same map, but a run reaches only one.
func Either(m map[string]int, largest bool) int {
	most, total := 0, 0
	if largest {
		for _, n := range m {
			most = max(most, n)
		}
		return most
	}
	for _, n := range m {
		total += n
	}
	return total
}

func None() int { return Total(nil) }

// The next functions loop more than once over a map, or over a map of their own,
// and the order makes no difference.

func Repeated(m map[string]int, n int) int {
	total := 0
	for range n {
		total += Total(m)
	}
	return total
}

func Nested(m map[string]int) int {
	pairs := 0
	for range m {
		for range m {
			pairs++
		}
	}
	return pairs
}

func TwoArguments(m map[string]int) bool { return SameKeys(m, m) }

func Local(n int) int { return Total(map[string]int{"a": 1, "b": n}) }
