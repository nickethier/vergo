// Package tables reads package tables of constants and calls functions of other
// packages that do the same or rotate a word.
package tables

import (
	"math/bits"
	"unicode/utf8"
)

// daysIn holds the length of each month outside a leap year.
var daysIn = [12]uint8{31, 28, 31, 30, 31, 30, 31, 31, 30, 31, 30, 31}

// Days panics unless month is from 0 to 11.
func Days(month int) uint8 { return daysIn[month] }

// DaysWord takes an index that may be too large for an int.
func DaysWord(month uint) uint8 { return daysIn[month] }

// grid leaves out some elements, which are zero.
var grid = [8]bool{1: true, 5: true, 7: true}

// Marked can never read outside the grid.
func Marked(x uint8) bool { return grid[x>>5] }

type class struct {
	low, high byte
	upper     bool
}

var classes = [...]class{{'0', '9', false}, {low: 'a', high: 'z'}, {'A', 'Z', true}, {}}

// In reads a whole element and two fields of others.
func In(kind int, b byte) bool {
	c := classes[kind]
	return c.low <= b && b <= classes[kind].high && c.upper == classes[kind&3].upper
}

// Marks counts marked elements, with a table read in a loop.
func Marks(n int) int {
	total := 0
	for i := 0; i < n; i++ {
		if grid[i] {
			total++
		}
	}
	return total
}

// First decodes the first character of s.
func First(s string) (rune, int) { return utf8.DecodeRuneInString(s) }

// Lowest returns the position of the lowest set bit, or 64.
func Lowest(x uint64) int { return bits.TrailingZeros64(x) }

// Spin rotates by any distance, also by a negative one.
func Spin(x uint64, k int) uint64 { return bits.RotateLeft64(x, k) }

const prime = 11400714785074694791

// Mix is one round of a hash. It rotates by a constant and multiplies by a
// large one.
func Mix(h, x uint64) uint64 { return bits.RotateLeft64(h^x, 27)*prime + 9650029242287828579 }

// Step adds one byte to an FNV hash.
func Step(h uint64, b byte) uint64 { return (h ^ uint64(b)) * 1099511628211 }
