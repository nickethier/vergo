// Package tables passes fixed tables from package variables to other functions.
package tables

import (
	"strings"
	"unicode"
)

// Space, Clean, Blank, Setting and Words use the table of white space in the
// unicode package, which goes through two or more functions.
func Space(r rune) bool { return unicode.IsSpace(r) }

func Clean(s string) string { return strings.TrimSpace(s) }

func Blank(s string) bool { return strings.TrimSpace(s) == "" }

// Setting splits a line such as "name = value  # comment".
func Setting(line string) (name, value string, ok bool) {
	if at := strings.IndexByte(line, '#'); at >= 0 {
		line = line[:at]
	}
	at := strings.IndexByte(line, '=')
	if at < 0 {
		return "", "", false
	}
	name = strings.TrimSpace(line[:at])
	return name, strings.TrimSpace(line[at+1:]), name != ""
}

type band struct{ from, to, fee int }

type tariff struct {
	name  string
	bands []band
	free  int // The first bands cost nothing.
}

var parcels = &tariff{
	name:  "parcels",
	bands: []band{{0, 1, 0}, {2, 5, 4}, {6, 10, 7}, {20, 30, 15}},
	free:  1,
}

var standard = parcels

var letters = &tariff{name: "letters", bands: []band{{0, 100, 1}}}

func fee(bands []band, weight int) (int, bool) {
	for _, b := range bands {
		if weight < b.from {
			break
		}
		if weight <= b.to {
			return b.fee, true
		}
	}
	return 0, false
}

func (t *tariff) paid(weight int) (int, bool) { return fee(t.bands[t.free:], weight) }

// Parcel passes a pointer, which paid follows to a part of a slice.
func Parcel(weight int) (int, bool) { return standard.paid(weight) }

// Either uses the same functions with two tables.
func Either(weight int, letter bool) (int, bool) {
	if letter {
		return letters.paid(weight)
	}
	return parcels.paid(weight)
}

func position(bands []band, weight int) int {
	low, high := 0, len(bands)
	for low < high {
		middle := int(uint(low+high) / 2)
		if bands[middle].to < weight {
			low = middle + 1
		} else {
			high = middle
		}
	}
	return low
}

// Position searches by halves.
func Position(weight int) int { return position(parcels.bands, weight) }

func label(t *tariff, weight int) string {
	if len(t.bands) > 2 && weight > t.bands[len(t.bands)-1].to {
		return t.name + "?"
	}
	return t.name
}

func Label(weight int) string { return label(parcels, weight) + label(letters, weight) }

// Same and Lower search the table of upper and lower case letters in the unicode
// package, through a pointer to one of its elements.
func Same(a, b string) bool { return strings.EqualFold(a, b) }

func Lower(r rune) rune { return unicode.ToLower(r) }

// Upper compares the character with constants from a table before it searches.
func Upper(r rune) bool { return unicode.IsUpper(r) }

type plan struct {
	name   string
	limits [2]int
}

var plans = []plan{{"free", [2]int{1, 2}}, {"team", [2]int{10, 25}}, {"firm", [2]int{100, 400}}}

func find(plans []plan, name string) *plan {
	for i := range plans {
		if plans[i].name == name {
			return &plans[i]
		}
	}
	return nil
}

func limit(p *plan, kind int) int { return p.limits[kind] }

// Limit checks the pointer that find returns.
func Limit(name string, yearly bool) int {
	p := find(plans, name)
	if p == nil {
		return 0
	}
	if yearly {
		return limit(p, 1)
	}
	return limit(p, 0)
}

// Unchecked panics for an unknown name.
func Unchecked(name string) int { return find(plans, name).limits[0] }

// Costly follows such pointers in a loop.
func Costly(names string) int {
	n := 0
	for _, r := range names {
		if p := find(plans, "free"); p != nil && r == 'f' {
			n += p.limits[1]
		}
	}
	return n
}

var regions = []string{"eu", "us", "asia"}

func among(list []string, name string) bool {
	for _, s := range list {
		if s == name {
			return true
		}
	}
	return false
}

var steps = [200]int32{3: 5, 64: -7, 65: 8, 199: 9}

// Step reads a table that is too long for a chain of tests.
func Step(i uint8) int32 { return steps[i] }

// Region passes a slice of strings to a function that only reads it.
func Region(name string) bool { return among(regions, name) }
