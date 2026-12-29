// Package loops has loops over iterators, and functions that Vergo follows
// through variables, structs and results.
package loops

import (
	"iter"
	"slices"
	"strings"
)

// EmptyPart loops over an iterator of Go's library.
func EmptyPart(s string) bool {
	for part := range strings.SplitSeq(s, ".") {
		if part == "" {
			return true
		}
	}
	return false
}

// Shelf has two iterators. Up keeps a copy of the shelf, and Boxes reads the
// shelf that it is called on.
type Shelf struct {
	Low, High []int
	Lift      int
}

func (s Shelf) Up() iter.Seq[int] {
	return func(yield func(int) bool) {
		for _, x := range s.Low {
			if !yield(x + s.Lift) {
				return
			}
		}
		for _, x := range s.High {
			if !yield(x + s.Lift) {
				return
			}
		}
	}
}

func (s *Shelf) Boxes(yield func(int, int) bool) {
	for i, x := range s.Low {
		if !yield(i, x+s.Lift) {
			return
		}
	}
}

// Sum changes the shelf while it loops over a copy.
func Sum(low, high []int) int {
	s := Shelf{Low: low, High: high, Lift: 1}
	sum := 0
	for x := range s.Up() {
		s.Lift = 100
		sum += x
	}
	return sum
}

// Moved changes the shelf that the iterator reads.
func Moved(low []int) int {
	s := &Shelf{Low: low, Lift: 1}
	sum := 0
	for i, x := range s.Boxes {
		s.Lift += i
		sum = sum*3 + x
	}
	return sum
}

func countdown(n int) iter.Seq[int] {
	return func(yield func(int) bool) {
		for n > 0 {
			n--
			if !yield(n) {
				return
			}
		}
	}
}

// Resumed loops over one iterator twice. The second loop goes on where the first
// one stopped.
func Resumed(n int) int {
	down := countdown(n & 7)
	sum := 0
	for x := range down {
		if x == 3 {
			break
		}
		sum += x
	}
	for x := range down {
		sum = sum*10 + x
	}
	return sum
}

func only(seq iter.Seq[int], keep func(int) bool) iter.Seq[int] {
	return func(yield func(int) bool) {
		for x := range seq {
			if keep(x) && !yield(x) {
				return
			}
		}
	}
}

// Odd builds a list from an iterator around another one.
func Odd(n int) []int {
	return slices.Collect(only(countdown(n&7), func(x int) bool { return x%2 == 1 }))
}

// Pairs leaves two loops at once.
func Pairs(n int) int {
	count := 0
outer:
	for x := range countdown(n & 7) {
		for y := range countdown(x) {
			if y == 1 {
				continue outer
			}
			if x == 2 {
				break outer
			}
			count += y
		}
	}
	return count
}

func numbers(from int) func() int {
	return func() int { from++; return from }
}

// Tickets has two functions with a count of their own.
func Tickets(n int) int {
	next := numbers(n)
	other := numbers(0)
	return next()*100 + next()*10 + other()
}

// Fee has a function that can be nil.
type Fee struct {
	Name string
	Of   func(int) int
}

func (f Fee) cost(x int) int {
	if f.Of == nil {
		return 0
	}
	return f.Of(x)
}

func times(k int) Fee {
	if k < 0 {
		k = 0
	}
	return Fee{Name: "times", Of: func(x int) int { return x * k }}
}

func total(x int, fees ...Fee) int {
	sum := 0
	for i, f := range fees {
		if f.Of != nil {
			sum += f.cost(x) + i*len(f.Name)
		}
	}
	return sum
}

// Fees passes structs with functions.
func Fees(x, k int) int {
	return total(x, times(k), Fee{Name: "times"}, Fee{Of: func(x int) int { return -x }}, times(2))
}

// Tags writes to a map through a function.
func Tags(app, env string) map[string]string {
	tags := map[string]string{}
	add := func(key, value string) {
		if value != "" {
			tags[key] = value
		}
	}
	add("app", app)
	add("env", env)
	return tags
}

func tally(xs []int) map[int]int {
	counts := map[int]int{}
	for _, x := range xs {
		counts[x]++
	}
	return counts
}

// Repeated gives the same answer for every order of the keys.
func Repeated(xs []int) bool {
	for _, n := range tally(xs) {
		if n > 1 {
			return true
		}
	}
	return false
}

// Weighed adds up in the order of the keys, which makes no difference.
func Weighed(xs []int) int {
	counts, sum := tally(xs), 0
	for x, n := range counts {
		if n == 1 {
			continue
		}
		sum += x * n
	}
	return sum
}

// Swapped changes a struct that holds a function.
func Swapped(x int) int {
	f := times(2)
	f.Of = nil
	if f.Of == nil {
		return x
	}
	return f.Of(x)
}
