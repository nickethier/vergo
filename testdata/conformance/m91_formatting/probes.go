// Package formatting writes numbers as text, trims sets of characters and
// panics with formatted messages.
package formatting

import (
	"errors"
	"fmt"
	"strconv"
	"strings"
)

func Itoa(n int) string { return strconv.Itoa(n) }

// Version adds a number to a text.
func Version(n uint8) string { return "v" + strconv.Itoa(int(n)) }

func Decimal(n int64) string { return strconv.FormatInt(n, 10) }

// Hex and Binary use the shifts that Go has for bases that are powers of two.
func Hex(n int64) string { return strconv.FormatInt(n, 16) }

func Binary(n uint16) string { return strconv.FormatUint(uint64(n), 2) }

// Base36 divides by a base that is no power of two.
func Base36(n uint64) string { return strconv.FormatUint(n, 36) }

// Appended writes behind the bytes of its input.
func Appended(b []byte, n int64) []byte { return strconv.AppendInt(b, n, 10) }

// Listed formats in a loop.
func Listed(ns []int8) string {
	out := ""
	for _, n := range ns {
		out += strconv.Itoa(int(n)) + ","
	}
	return out
}

// Unit removes the number in front of a unit, as in "12px".
func Unit(size string) string { return strings.TrimLeft(size, "0123456789") }

// Folder removes every slash at the end. A set of one byte has its own loop.
func Folder(path string) string { return strings.TrimRight(path, "/") }

func Sentence(s string) string { return strings.TrimRight(s, ".!? ") }

func Unquoted(s string) string { return strings.Trim(s, `"'`) }

// Region panics with a formatted text.
func Region(name string) string {
	if name == "" {
		panic(fmt.Sprintf("bad region %q", name))
	}
	return name
}

// Limit panics with an error.
func Limit(n int) int {
	if n < 0 || n > 100 {
		panic(fmt.Errorf("limit %d is out of range", n))
	}
	return n
}

var errOdd = errors.New("odd number")

func half(n int) (int, error) {
	if n%2 != 0 {
		return 0, errOdd
	}
	return n / 2, nil
}

// Half panics with the error of a call.
func Half(n int) int {
	h, err := half(n)
	if err != nil {
		panic(err)
	}
	return h
}

type code int

// Code panics with a number of a named type.
func Code(n int) int {
	if n > 3 {
		panic(code(n))
	}
	return n
}

// Quotient evaluates the arguments of the message before it panics.
func Quotient(n, d int) int {
	if n < 0 {
		panic("negative " + strconv.Itoa(n/d) + fmt.Sprintf(" of %d", n))
	}
	return n
}

// Check puts a formatted text into an error.
func Check(n int) error {
	if n < 0 {
		return errors.New(fmt.Sprintf("negative number %d", n))
	}
	return nil
}

// Padded fills a local array of bytes from the end.
func Padded(n uint8) string {
	var digits [4]byte
	for i := range digits {
		digits[i] = '0'
	}
	for i := len(digits) - 1; n > 0; i-- {
		digits[i] = '0' + n%10
		n /= 10
	}
	return string(digits[:])
}

// fill writes to the memory of its caller.
func fill(part []byte, b byte) int {
	for i := range part {
		part[i] = b
	}
	return len(part)
}

// Framed lends parts of an array to a function that writes to them. The rest of
// the array keeps its contents.
func Framed(b byte) string {
	var line [8]byte
	line[0], line[7] = '[', ']'
	n := fill(line[1:7], '.')
	n -= fill(line[2:4], b)
	line[n] = '|'
	return string(line[:n+1]) + string(line[6:])
}

// Beyond can panic when it writes to the array and when it cuts it.
func Beyond(i, j int) string {
	var cells [3]byte
	cells[i] = 'x'
	return string(cells[i:j])
}

// Quoted escapes characters.
func Quoted(s string) string { return strconv.Quote(s) }
