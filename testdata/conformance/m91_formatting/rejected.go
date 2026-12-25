package formatting

import (
	"fmt"
	"strconv"
	"strings"
)

// Aligned needs the text that fmt.Sprintf makes.
func Aligned(s string) string { return fmt.Sprintf("%-8s|", s) }

// Quoted escapes characters.
func Quoted(s string) string { return strconv.Quote(s) }

// Accent has a set with a character of two bytes.
func Accent(s string) string { return strings.TrimLeft(s, "é") }

// Any gets its set from the caller.
func Any(s, set string) string { return strings.TrimLeft(s, set) }

type endless int

func (e endless) String() string {
	for e != 0 {
	}
	return ""
}

// Endless would call the String method, which may never return.
func Endless(n int) int {
	if n > 3 {
		panic(fmt.Sprintf("bad value %v", endless(n)))
	}
	return n
}

// Passed formats a slice of arguments.
func Passed(args []any) int {
	if len(args) > 3 {
		panic(fmt.Sprintf("too many: %v", args...))
	}
	return len(args)
}

// Alias keeps a slice of an array that changes later.
func Alias(b byte) byte {
	var cells [2]byte
	part := cells[:]
	cells[0] = b
	return part[0]
}

// Through writes to an array through a slice.
func Through(b byte) byte {
	var cells [2]byte
	part := cells[:]
	part[0] = b
	return cells[0]
}

func both(a, b []byte) byte {
	a[1] = 7
	return b[0]
}

// Overlap passes two parts that share a cell.
func Overlap() byte {
	var cells [3]byte
	return both(cells[:2], cells[1:])
}

func same(part []byte) []byte { return part }

// Kept gets a part of the array back.
func Kept(b byte) byte {
	var cells [2]byte
	part := same(cells[:])
	cells[0] = b
	return part[0]
}

// Escapes returns the memory of the array.
func Escapes(b byte) []byte {
	var cells [2]byte
	cells[0] = b
	return cells[:]
}

func grow(part []byte, b byte) int { return len(append(part, b)) }

// Grown lets a function append behind a part of the array.
func Grown(b byte) byte {
	var cells [2]byte
	n := grow(cells[:1], b)
	return cells[n-1]
}

// Snapshot returns a copy from before a later write. The check of slices does
// not tell the copy from the array.
func Snapshot(b byte) (before, after string) {
	var pair [2]byte
	pair[0] = b
	before = string(pair[:])
	pair[0]++
	pair[1] = b
	return before, string(pair[:])
}
