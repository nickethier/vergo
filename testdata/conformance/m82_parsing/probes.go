// Package parsing reads numbers with strconv and returns errors of its own types.
package parsing

import (
	"errors"
	"fmt"
	"strconv"
	"strings"
)

// Port, Number, Signed, Small, Hex and Flag call the parsers of strconv.
func Port(s string) (int, error) {
	n, err := strconv.ParseUint(s, 10, 16)
	if err != nil {
		return 0, err
	}
	return int(n), nil
}

func Number(s string) (int, error) { return strconv.Atoi(s) }

func Signed(s string) (int64, error) { return strconv.ParseInt(s, 10, 64) }

func Small(s string) (int64, error) { return strconv.ParseInt(s, 10, 8) }

func Hex(s string) (uint64, error) { return strconv.ParseUint(s, 16, 32) }

func Flag(s string) (bool, error) { return strconv.ParseBool(s) }

// Quantity replaces the error of strconv by its own.
func Quantity(s string) (int, error) {
	n, err := strconv.Atoi(strings.Clone(s))
	if err != nil {
		return 0, errors.New("quantity: not a number")
	}
	if n < 1 || n > 99 {
		return 0, &RangeError{Name: "quantity", Value: n, Max: 99}
	}
	return n, nil
}

// A RangeError is an ordinary error type with fields.
type RangeError struct {
	Name       string
	Value, Max int
	Cause      error
}

func (e *RangeError) Error() string {
	return fmt.Sprintf("%s: %d is over %d: %v", e.Name, e.Value, e.Max, e.Cause)
}

func outOfRange(name string, value, limit int) *RangeError {
	return &RangeError{Name: name, Value: value, Max: limit, Cause: errors.New("limit")}
}

// Percent uses a function that makes the error.
func Percent(n int) (int, error) {
	if n < 0 || n > 100 {
		return 0, outOfRange("percent", n, 100)
	}
	return n, nil
}

// Average computes a field of the error, which can panic.
func Average(sum, count int) error {
	if sum > 100 {
		return &RangeError{Name: "average", Value: sum / count, Max: 100}
	}
	return nil
}

// Typed returns a nil pointer as an error, which is not a nil error.
func Typed(n int) error {
	if n > 100 {
		return outOfRange("typed", n, 100)
	}
	var e *RangeError
	return e
}

// A Code is an error that is a number.
type Code int

const (
	Full Code = iota + 1
	Late
	Closed
)

func (c Code) Error() string {
	switch c {
	case Full:
		return "full"
	case Late:
		return "late"
	}
	return "closed"
}

func admit(count, hour int) (int, error) {
	if hour >= 22 {
		return 0, Closed
	}
	if count >= 40 {
		return 40, Full
	}
	if hour >= 20 {
		return count, Late
	}
	return count + 1, nil
}

func describe(name string, err error) error {
	switch err {
	case Full:
		return outOfRange(name, 40, 40)
	case Late:
		return nil
	}
	return err
}

// Admit tells the errors of admit apart.
func Admit(count, hour int) (int, error) {
	n, err := admit(count, hour)
	if err != nil && err != Late {
		return n, describe("room", err)
	}
	return n, nil
}

// Tolerate passes a chosen error on.
func Tolerate(count, hour int, strict bool) (int, error) {
	n, err := admit(count, hour)
	if err == Late && !strict {
		err = nil
	}
	if Full == err {
		n = 39
	}
	return n, describe("room", err)
}

// Wrapped formats an error whose Error method is harmless.
func Wrapped(count, hour int) error {
	if _, err := admit(count, hour); err != nil {
		return fmt.Errorf("room: %w", err)
	}
	return nil
}

// Wraps formats an error of strconv, whose Error method quotes the text.
func Wraps(s string) (int, error) {
	n, err := strconv.Atoi(s)
	if err != nil {
		return 0, fmt.Errorf("number: %w", err)
	}
	return n, nil
}

// Setting formats an error of strconv that a helper returned.
func Setting(s string, line int) (int64, error) {
	n, err := Small(s)
	if err != nil {
		return -1, fmt.Errorf("line %d: %v", line, err)
	}
	return n, nil
}

// A Counter's method returns such an error after a write.
type Counter struct{ Count, Limit int }

func (c *Counter) Add(n int) error {
	if n <= 0 {
		return Closed
	}
	if n > c.Limit-c.Count {
		return &RangeError{Name: "counter", Value: n, Max: c.Limit}
	}
	c.Count += n
	return nil
}

// Digits returns such an error from a loop.
func Digits(s string) (int, error) {
	n := 0
	for i := 0; i < len(s); i++ {
		if s[i] < '0' || s[i] > '9' {
			return i, &RangeError{Name: "digit " + s, Value: i}
		}
		n++
	}
	return n, nil
}

// Total calls a parser in a loop.
func Total(s string) (total int, err error) {
	for s != "" {
		at := strings.IndexByte(s, ',')
		if at < 0 {
			at = len(s)
		}
		n, err := strconv.Atoi(s[:at])
		if err != nil {
			return total, err
		}
		total += n
		if at == len(s) {
			return total, nil
		}
		s = s[at+1:]
	}
	return total, nil
}
