// Package steps has loops that call functions which can panic or return
// strings.
package steps

import (
	"errors"
	"strings"
)

func quotient(n, d uint16) uint16 { return n / d }

// Divisions counts how often n can be divided before it is zero.
func Divisions(n, d uint16) int {
	count := 0
	for n != 0 {
		n = quotient(n, d)
		count++
	}
	return count
}

// LastField returns what follows the last comma.
func LastField(s string) string {
	for {
		_, rest, ok := strings.Cut(s, ",")
		if !ok {
			return s
		}
		s = rest
	}
}

func follows(s, prefix string) bool {
	return len(s) >= len(prefix) && s[:len(prefix)] == prefix
}

// Repeats counts how often s starts with unit.
func Repeats(s, unit string) int {
	count := 0
	for unit != "" && follows(s, unit) {
		s = s[len(unit):]
		count++
	}
	return count
}

func at(s string, i int) int { return int(s[i]) }

// Slope calls a function twice in one expression. Its last call panics if n is
// not below the length.
func Slope(s string, n int) int {
	sum := 0
	for i := 0; i < n; i++ {
		sum += at(s, i+1) - at(s, i)
	}
	return sum
}

func pop(s string) (string, byte) { return s[:len(s)-1], s[len(s)-1] }

// Unwrap removes the same byte from the end n times, and calls pop before it
// decides whether to go on.
func Unwrap(s string, last byte, n int) string {
	for range n {
		rest, c := pop(s)
		if c != last {
			break
		}
		s = rest
	}
	return s
}

func trim(s string) string {
	for s != "" && s[0] == ' ' {
		s = s[1:]
	}
	return s
}

// Words calls a function that has a loop. Milestone 70 covers those.
func Words(s string) int {
	n := 0
	for s = trim(s); s != ""; s = trim(s[1:]) {
		n++
	}
	return n
}

type item struct {
	name  string
	price int
}

func (i item) cost() int { return i.price * len(i.name) }

func reduced(i item, by int) (item, error) {
	if i.price < by {
		return item{}, errors.New("too cheap")
	}
	i.price -= by
	return i, nil
}

// Costs calls functions that take and return a struct, and one that can fail.
func Costs(name string, n, by int) int {
	total := 0
	for price := range n {
		i, err := reduced(item{name, price}, by)
		if err != nil {
			total--
			continue
		}
		total += i.cost()
	}
	return total
}

func quoted(s string) string { return "<" + s + ">" }

// Quoted calls a function that joins strings.
func Quoted(s string, n int) string {
	for range n {
		s = quoted(s)
	}
	return s
}
