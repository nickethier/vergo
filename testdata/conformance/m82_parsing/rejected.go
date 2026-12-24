package parsing

import (
	"errors"
	"fmt"
	"strconv"
)

// Wraps formats an error of strconv, whose Error method has loops.
func Wraps(s string) error {
	if _, err := strconv.Atoi(s); err != nil {
		return fmt.Errorf("number: %w", err)
	}
	return nil
}

// Based leaves the base open, so its model needs every prefix and base.
func Based(s string, base int) (uint64, error) { return strconv.ParseUint(s, base, 64) }

var formatted int

type counting struct{ n int }

func (c counting) Error() string { formatted++; return "counting" }

func countingError(n int) error {
	if n > 0 {
		return counting{n}
	}
	return nil
}

// Counts formats an error whose Error method changes a variable.
func Counts(n int) error {
	if err := countingError(n); err != nil {
		return fmt.Errorf("counts: %w", err)
	}
	return nil
}

type spinning struct{ n int }

func (s *spinning) Error() string {
	for {
	}
}

// Spins formats an error whose Error method never returns.
func Spins(n int) error {
	var err error = errors.New("spins")
	if n > 0 {
		err = &spinning{n}
	}
	return fmt.Errorf("spins: %w", err)
}

// Same compares two errors that are not constants of one type.
func Same(n int) bool {
	_, err := admit(n, n)
	return err == errFixed
}

var errFixed = errors.New("fixed")

// Computed compares an error that could be the number zero.
func Computed(n int) bool {
	_, err := computed(n)
	return err == Late
}

func computed(n int) (int, error) { return n, Code(n) }

// Kept reads a field of an error after it became one.
func Kept(n int) (int, error) {
	e := &RangeError{Value: n}
	var err error = e
	e.Value++
	return e.Value, err
}

// Text calls the Error method.
func Text(n int) string {
	_, err := admit(n, n)
	if err == nil {
		return ""
	}
	return err.Error()
}

// Asserted looks at the type of an error.
func Asserted(n int) bool {
	_, err := admit(n, n)
	_, ok := err.(Code)
	return ok
}

// Is follows the errors that an error wraps.
func Is(n int) bool {
	_, err := admit(n, n)
	return errors.Is(err, Late)
}
