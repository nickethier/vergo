package parsing

import (
	"errors"
	"fmt"
	"strconv"
)

// Disguised puts an error of its own into an error of strconv, whose Error
// method calls the one inside.
func Disguised(n int) error {
	if n > 0 {
		var err error = &strconv.NumError{Func: "Disguised", Err: counting{n}}
		return fmt.Errorf("disguised: %w", err)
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

// Same compares with an error variable, which Vergo models since milestone 100.
func Same(n int) bool {
	_, err := admit(n, n)
	return err == errFixed
}

var errFixed = errors.New("fixed")

// Computed compares an error that could be the number zero. Vergo models it by its
// type and value now.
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

// Text calls the Error method, which Vergo models since milestone 130.
func Text(n int) string {
	_, err := admit(n, n)
	if err == nil {
		return ""
	}
	return err.Error()
}

// Asserted looks at the type of an error, which Vergo models since milestone 100.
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

func pass(err error) error { return err }

// Passed formats two errors that went through the same helper. Only the
// first is harmless.
func Passed(s string, n int) error {
	_, parsed := strconv.Atoi(s)
	if err := pass(parsed); err != nil {
		return fmt.Errorf("passed: %w and %w", err, pass(countingError(n)))
	}
	return nil
}
