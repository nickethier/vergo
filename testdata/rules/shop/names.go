package shop

import (
	"cmp"
	"slices"
	"strings"
)

// Contact is a line in the list of customers.
type Contact struct {
	Family string
	Given  string
	Orders int
}

// ByFamily sorts a copy of the list by the family name.
func ByFamily(contacts []Contact) []Contact {
	out := slices.Clone(contacts)
	slices.SortFunc(out, func(a, b Contact) int { return strings.Compare(a.Family, b.Family) })
	return out
}

// CompareContacts orders by family name, then by given name, and puts the one
// with more orders first if both are the same.
func CompareContacts(a, b Contact) int {
	if c := strings.Compare(a.Family, b.Family); c != 0 {
		return c
	}
	if c := strings.Compare(a.Given, b.Given); c != 0 {
		return c
	}
	return cmp.Compare(b.Orders, a.Orders)
}
