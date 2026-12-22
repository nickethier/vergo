// Package failing returns errors from ordinary validation code.
package failing

import (
	"errors"
	"fmt"
	"strconv"
)

var errSmall = errors.New("too small")

type Window struct{ Low, High uint64 }

// Divide returns an error instead of a quotient for a zero divisor.
func Divide(x, y uint64) (uint64, error) {
	if y == 0 {
		return 0, errors.New("division by zero")
	}
	return x / y, nil
}

func inRange(n int) error {
	if n < 0 || n > 100 {
		return errors.New("out of range: " + strconv.Itoa(n))
	}
	return nil
}

// Percent propagates the error of a helper.
func Percent(n int) (int, error) {
	if err := inRange(n); err != nil {
		return 0, err
	}
	return 100 - n, nil
}

// Allowed uses a comparison with nil as a value rather than a branch.
func Allowed(n int) bool { return inRange(n) == nil }

// Validate has a single error result on a record receiver.
func (w Window) Validate() error {
	if w.Low > w.High {
		return errors.New("empty window")
	}
	return nil
}

// First guards a slice access with an error.
func First(xs []uint64) (uint64, error) {
	if len(xs) == 0 {
		return 0, errors.New("empty slice")
	}
	return xs[0], nil
}

// Drain returns an error from inside a loop.
func Drain(n, stop uint8) (uint8, error) {
	for n != 0 {
		if n == stop {
			return n, errors.New("stopped at " + strconv.Itoa(int(n)))
		}
		n--
	}
	return n, nil
}

// Nonzero reports an error for the first zero element.
func Nonzero(xs []uint64) error {
	for _, x := range xs {
		if x == 0 {
			return errors.New("zero element")
		}
	}
	return nil
}

// Formatted calls a variadic constructor.
func Formatted(n uint64) error {
	if n == 0 {
		return fmt.Errorf("bad value %d", n)
	}
	return nil
}

// Sentinel reads a package variable.
func Sentinel(n uint64) error {
	if n == 0 {
		return errSmall
	}
	return nil
}

// Same compares two errors, which needs their identity.
func Same(m, n int) bool { return inRange(m) == inRange(n) }

// Text inspects a message.
func Text(n int) string { return inRange(n).Error() }

// Accepts takes an error from its caller.
func Accepts(err error) bool { return err == nil }

// Carried keeps an error live across iterations.
func Carried(n uint8) error {
	var err error
	for n != 0 {
		if n == 7 {
			err = errors.New("seven")
		}
		n--
	}
	return err
}

// Each calls a helper with an error result inside a loop.
func Each(n uint8) error {
	for n != 0 {
		if err := inRange(int(n)); err != nil {
			return err
		}
		n--
	}
	return nil
}
