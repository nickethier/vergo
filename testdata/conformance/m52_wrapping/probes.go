// Package bank builds errors the way services do, with fmt.Errorf and package
// variables.
package bank

import (
	"errors"
	"fmt"
	"io"
	"strconv"
)

var ErrInsufficient = errors.New("insufficient funds")

var errClosed = fmt.Errorf("account: %w", errors.New("closed"))

type State int

const (
	Open State = iota
	Closed
)

// String has a model that always returns, so formatting a State is harmless.
func (s State) String() string {
	if s == Open {
		return "open"
	}
	return "closed"
}

type Account struct {
	Balance int64
	State   State
}

// Withdraw uses both package variables and formats two integers.
func (a *Account) Withdraw(n int64) error {
	if a.State != Open {
		return errClosed
	}
	if n <= 0 {
		return fmt.Errorf("bad amount %d for balance %d", n, a.Balance)
	}
	if n > a.Balance {
		return ErrInsufficient
	}
	a.Balance -= n
	return nil
}

// validPort formats a number that strconv.Itoa has already turned into text.
func validPort(p int) error {
	if p < 1 || p > 65535 {
		return fmt.Errorf("port %s out of range", strconv.Itoa(p))
	}
	return nil
}

// ParsePort wraps the error of a helper.
func ParsePort(p int) (uint16, error) {
	if err := validPort(p); err != nil {
		return 0, fmt.Errorf("parse: %w", err)
	}
	return uint16(p), nil
}

// Wrap makes an error even out of a nil one.
func Wrap(p int) error { return fmt.Errorf("port: %w", validPort(p)) }

// Audit formats a struct whose field has a String method.
func (a Account) Audit() error {
	if a.Balance < 0 {
		return fmt.Errorf("bad account %+v", a)
	}
	return nil
}

// Share computes an argument that can panic.
func Share(total, n int64) error {
	if total < 0 {
		return fmt.Errorf("share %d", total/n)
	}
	return nil
}

// Drain builds an error inside a loop.
func Drain(n, stop uint8) (uint8, error) {
	for n != 0 {
		if n == stop {
			return n, fmt.Errorf("stopped at %d", n)
		}
		n--
	}
	return n, nil
}

// Eof reads a variable of another package.
func Eof(n int) error {
	if n == 0 {
		return io.EOF
	}
	return nil
}
