package main

import "testing"

const placesSource = `package pay

import "slices"

type Seat struct{ Row, Number int }

type Plan struct {
	Name  string
	Seats []Seat
}

// Drop leaves out the front rows.
func (p Plan) Drop(first int) Plan {
	var left []Seat
	for _, s := range p.Seats {
		if s.Row >= first {
			left = append(left, s)
		}
	}
	p.Seats = left
	return p
}

func Affordable(prices []int, limit int) []int {
	out := make([]int, 0)
	for i := 0; i < len(prices); i++ {
		if prices[i] > limit {
			continue
		}
		out = append(out, prices[i])
	}
	return out
}

func Has(prices []int, price int) bool {
	for _, p := range prices {
		if p == price {
			return true
		}
	}
	return false
}

func Listed(prices []int, price int) bool {
	_, ok := slices.BinarySearch(prices, price)
	return ok
}

func Slot(prices []int, price int) []int {
	i, _ := slices.BinarySearch(prices, price)
	return slices.Insert(prices, i, price)
}

// Level is the first step that reaches n.
func Level(steps []int32, n int32) int {
	low, high := 0, len(steps)
	for low < high {
		middle := low + (high-low)/2
		if steps[middle] < n {
			low = middle + 1
		} else {
			high = middle
		}
	}
	return low
}
`

const placesTests = `package pay

import "slices"

func RuleDropHas(p Plan, first int, s Seat) bool {
	return slices.Contains(p.Drop(first).Seats, s) == (s.Row >= first && slices.Contains(p.Seats, s))
}
func RuleAffordableHas(prices []int, limit, price int) bool {
	return Has(Affordable(prices, limit), price) == (price <= limit && Has(prices, price))
}
func RuleListed(prices []int, price int) bool {
	return !slices.IsSorted(prices) || Listed(prices, price) == slices.Contains(prices, price)
}
func RuleSlotSorted(prices []int, price int) bool {
	return !slices.IsSorted(prices) || slices.IsSorted(Slot(prices, price))
}
func RuleLevelReaches(steps []int32, n int32) bool {
	i := Level(steps, n)
	return i == len(steps) || steps[i] >= n || !slices.IsSorted(steps)
}
func RuleLevelFirst(steps []int32, n int32, i int) bool {
	return !slices.IsSorted(steps) || i < 0 || i >= Level(steps, n) || steps[i] < n
}

// Wrong for a seat in the first row that is left.
func RuleFalseDropHas(p Plan, first int, s Seat) bool {
	return slices.Contains(p.Drop(first).Seats, s) == (s.Row > first && slices.Contains(p.Seats, s))
}

// Wrong if the list is not sorted.
func RuleFalseListed(prices []int, price int) bool {
	return len(prices) > 3 || Listed(prices, price) == slices.Contains(prices, price)
}

// Wrong if the price is already there.
func RuleFalseSlotSorted(prices []int, price int) bool {
	if !slices.IsSorted(prices) {
		return true
	}
	out := Slot(prices, price)
	return slices.IsSorted(out) && !(len(out) == 5 && out[2] == out[3])
}
`

// A search in a list that a function filtered or sorted depends on what holds at
// every place of the list.
func TestPlaceRules(t *testing.T) {
	proveRules(t, placesSource, placesTests, 9)
}
