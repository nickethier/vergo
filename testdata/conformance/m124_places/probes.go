// Package places has functions that change lists, arrays and structs where they are.
package places

import (
	"errors"
	"strings"
)

type row struct {
	key  int
	vals []int
	done bool
}

type table struct{ rows []row }

func (t *table) add(key, v int) {
	for i := range t.rows {
		if r := &t.rows[i]; r.key == key {
			r.vals = append(r.vals, v)
			return
		}
	}
	t.rows = append(t.rows, row{key: key, vals: []int{v}})
}

// Grouped groups numbers by their last digit. It returns the number of groups
// and the length of the longest one.
func Grouped(xs []int) (groups, longest int) {
	var t table
	for _, x := range xs {
		t.add(x%10, x)
	}
	for _, r := range t.rows {
		longest = max(longest, len(r.vals))
	}
	return len(t.rows), longest
}

// Kept keeps the positive numbers. The result uses the memory of xs.
func Kept(xs []int) []int {
	out := xs[:0]
	for _, x := range xs {
		if x > 0 {
			out = append(out, x)
		}
	}
	return out
}

// Masked replaces the first part of a text with dots.
func Masked(s string) string {
	parts := strings.Split(s, ".")
	parts[0] = "*"
	return strings.Join(parts, ".")
}

// Framed builds a frame in a local array.
func Framed(kind byte, body []byte) []byte {
	var frame [4]byte
	out := append(frame[:0], kind, byte(len(body)))
	return append(out, body...)
}

// Most counts numbers in an array. It returns one that occurs most often.
func Most(xs []int) int {
	var counts [3]int
	for _, x := range xs {
		if x >= 0 && x < len(counts) {
			counts[x]++
		}
	}
	best := 0
	for i, n := range counts {
		if n > counts[best] {
			best = i
		}
	}
	return best
}

type order struct {
	units, limit int
	notes        []string
}

var errUnits = errors.New("no units")

func (o *order) normalize() error {
	if o.units <= 0 {
		return errUnits
	}
	o.limit = max(o.limit, 1)
	o.units = min(o.units, o.limit)
	o.notes = append(o.notes, "ok")
	return nil
}

// Units passes the address of a local struct to a method that changes it.
func Units(units, limit int) (int, bool) {
	o := order{units: units, limit: limit}
	if err := o.normalize(); err != nil {
		return 0, false
	}
	return o.units, len(o.notes) == 1
}
