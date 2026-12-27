package shop

import (
	"iter"
	"strings"
)

// Crate holds the weights of its items in grams, in two layers.
type Crate struct{ Top, Bottom []int }

// Weights goes over the items from the top.
func (p Crate) Weights() iter.Seq[int] {
	return func(yield func(int) bool) {
		for _, w := range p.Top {
			if !yield(w) {
				return
			}
		}
		for _, w := range p.Bottom {
			if !yield(w) {
				return
			}
		}
	}
}

// Heavy reports whether an item weighs more than limit.
func (p Crate) Heavy(limit int) bool {
	for w := range p.Weights() {
		if w > limit {
			return true
		}
	}
	return false
}

// HasStop reports whether a route such as "Graz/Linz/Wien" has a stop.
func HasStop(route, stop string) bool {
	for s := range strings.SplitSeq(route, "/") {
		if s == stop {
			return true
		}
	}
	return false
}

// Codes goes over the codes on a label, without the empty ones.
func Codes(label []string) iter.Seq2[int, string] {
	return func(yield func(int, string) bool) {
		for i, code := range label {
			if code != "" && !yield(i, code) {
				return
			}
		}
	}
}

// FirstCode returns the position of the first code, or -1.
func FirstCode(label []string) int {
	for i := range Codes(label) {
		return i
	}
	return -1
}

// CountCodes counts the codes.
func CountCodes(label []string) int {
	n := 0
	for range Codes(label) {
		n++
	}
	return n
}

// Fee is one of the fees on a crate.
type Fee struct {
	name  string
	price func(grams int) int
}

func flat(cents int) Fee { return Fee{"flat", func(int) int { return cents }} }

func byWeight(cents int) Fee {
	if cents < 1 {
		cents = 1
	}
	return Fee{name: "weight", price: func(grams int) int { return grams / 100 * cents }}
}

// Postage adds up fees. A fee without a price is free.
func Postage(grams int, fees ...Fee) int {
	sum := 0
	for _, s := range fees {
		if s.price == nil {
			continue
		}
		sum += s.price(grams)
	}
	return sum
}

// Retries returns a function that says whether to try again.
func Retries(limit int) func() bool {
	return func() bool {
		if limit <= 0 {
			return false
		}
		limit--
		return true
	}
}

// CrateLabels collects the labels of a crate. Empty ones are left out.
func CrateLabels(from, to, note string) map[string]string {
	labels := map[string]string{}
	add := func(key, value string) {
		if value != "" {
			labels["crate."+key] = value
		}
	}
	add("from", from)
	add("to", to)
	add("note", note)
	return labels
}

// Depots counts the crates in each depot.
func Depots(names []string) map[string]int {
	counts := map[string]int{}
	for _, name := range names {
		if name != "" {
			counts[name]++
		}
	}
	return counts
}

// Scales holds what two scales showed.
type Scales struct{ Front, Back []float64 }

// All goes over the readings of both.
func (s Scales) All() iter.Seq[float64] {
	return func(yield func(float64) bool) {
		for _, x := range s.Front {
			if !yield(x) {
				return
			}
		}
		for _, x := range s.Back {
			if !yield(x) {
				return
			}
		}
	}
}

// Total adds up the readings.
func (s Scales) Total() float64 {
	total := 0.0
	for x := range s.All() {
		total += x
	}
	return total
}
