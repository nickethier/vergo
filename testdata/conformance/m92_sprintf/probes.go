// Package sprintf formats strings and whole numbers.
package sprintf

import (
	"errors"
	"fmt"
)

// Key joins two names, as for a cache.
func Key(tenant, name string) string { return fmt.Sprintf("%s:%s", tenant, name) }

type Kind string

// Label mixes a named string type, a number and a percent sign.
func Label(kind Kind, n int) string { return fmt.Sprintf("%v-%d%%", kind, n) }

// Page has a number of a type without a sign.
func Page(path string, n uint16) string { return fmt.Sprintf("%s?page=%d", path, n) }

// Widths writes numbers of several types.
func Widths(a int8, b uint8, c int64, d uint64) string {
	return fmt.Sprintf("%d %v %d %v", a, b, c, d)
}

// Next formats a calculated number, which can wrap around.
func Next(n uint32) string { return fmt.Sprintf("#%d", n+1) }

type Level int8

func (l Level) String() string {
	if l > 0 {
		return "high"
	}
	return "low"
}

// Number writes a type with a String method, which %d does not call.
func Number(l Level) string { return fmt.Sprintf("level %d", l) }

// Constant has no arguments.
func Constant() string { return fmt.Sprintf("100%%") }

// Pairs formats in a loop.
func Pairs(ns []int16) string {
	out := ""
	for i, n := range ns {
		out += fmt.Sprintf("%d=%d;", i, n)
	}
	return out
}

// Same compares formatted texts.
func Same(a, b int) bool { return fmt.Sprintf("id-%d", a) == fmt.Sprintf("id-%d", b) }

// Both uses one text as a result and in an error.
func Both(n int) (string, error) {
	text := fmt.Sprintf("item %d", n)
	if n < 0 {
		return text, errors.New(text)
	}
	return text, nil
}

// Date has numbers with a width, filled up with zeros.
func Date(year int, month uint8) string { return fmt.Sprintf("%04d-%02d", year, month) }

// Cells fills numbers up with spaces on either side.
func Cells(a int64, b uint16) string { return fmt.Sprintf("|%6d|%-5d|", a, b) }
