package shop

import (
	"slices"
	"sort"
)

// sortedDays puts the days in order, once each. It uses the memory of its
// argument.
func sortedDays(days []int) []int {
	slices.Sort(days)
	return slices.Compact(days)
}

// addDeliveryDay returns the days with one more, in order.
func addDeliveryDay(days []int, day int) []int {
	return sortedDays(append(slices.Clone(days), day))
}

// addDaysFromEnd appends the days that count back from the end of a month.
func addDaysFromEnd(days, fromEnd []int, last int) []int {
	for _, d := range fromEnd {
		if day := last + 1 + d; day > 0 && day <= last {
			days = append(days, day)
		}
	}
	return days
}

func openingDays(first, fromEnd, last int) []int {
	days := addDaysFromEnd([]int{first}, []int{fromEnd}, last)
	return sortedDays(days)
}

// A rota says who works when.
type rota struct {
	shifts []rotaShift
	edits  int
}

type rotaShift struct{ start, hours int }

func swapShifts(shifts []rotaShift, i, j int) { shifts[i], shifts[j] = shifts[j], shifts[i] }

func capHours(shifts []rotaShift, limit int) {
	for i := range shifts {
		shifts[i].hours = min(shifts[i].hours, limit)
	}
}

func (r *rota) add(s rotaShift) {
	r.edits++
	r.shifts = append(r.shifts, s)
	if n := len(r.shifts); n > 1 && s.start < r.shifts[n-2].start {
		swapShifts(r.shifts, n-1, n-2)
	}
}

func rotaOf(first, second rotaShift, limit int) []rotaShift {
	r := &rota{}
	r.add(first)
	r.add(second)
	capHours(r.shifts, limit)
	return r.shifts
}

// insertName puts a name at a place in a list.
func insertName(names []string, at int, name string) []string {
	names = append(names, "")
	copy(names[at+1:], names[at:])
	names[at] = name
	return names
}

func renameAt(names []string, at int, name string) []string {
	out := slices.Clone(names)
	setName(out, at, name)
	return out
}

func setName(names []string, at int, name string) {
	if at >= 0 && at < len(names) {
		names[at] = name
	}
}

// ownersFirst sorts all names but the first one.
func ownersFirst(names []string) []string {
	out := slices.Clone(names)
	if len(out) > 1 {
		sort.Strings(out[1:])
	}
	return out
}

// rotaKey joins the parts of a key in a new list.
func rotaKey(prefix string, id []byte) []byte {
	key := make([]byte, len(prefix)+len(id))
	copy(key[copy(key, prefix):], id)
	return key
}
