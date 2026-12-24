// Package order declares methods on named numbers and Booleans.
package order

import (
	"errors"
	"fmt"
)

type State int

const (
	Draft State = iota
	Open
	Closed
)

// CanEdit is the smallest useful method on a named number.
func (s State) CanEdit() bool { return s == Draft || s == Open }

// Next calls another method on the same value and returns the named type.
func (s State) Next() State {
	if s.CanEdit() {
		return s + 1
	}
	return s
}

type Level uint8

const maxLevel Level = 10

// Raise adds without passing the maximum, or wrapping around.
func (l Level) Raise(by Level) Level {
	if l >= maxLevel || by >= maxLevel-l {
		return maxLevel
	}
	return l + by
}

// Climb calls a method inside a loop.
func Climb(l Level, n uint8) Level {
	for n != 0 {
		l = l.Raise(1)
		n--
	}
	return l
}

type Cents int64

// Share returns an error or a rounded share.
func (c Cents) Share(n int64) (Cents, error) {
	if n <= 0 {
		return 0, errors.New("nobody to pay")
	}
	return c / Cents(n), nil
}

// Per panics when n is zero.
func (c Cents) Per(n int64) Cents { return c / Cents(n) }

type Access bool

// Or combines a named Boolean with a plain one.
func (a Access) Or(owner bool) Access { return a || Access(owner) }

// Job gets the methods of State by embedding it.
type Job struct {
	State
	Tries uint8
}

// Retry calls a promoted method.
func (j Job) Retry() bool { return j.CanEdit() && j.Tries < 3 }

// Advance replaces a field with the result of a method on it.
func (j *Job) Advance() bool {
	before := j.State
	j.State = j.State.Next()
	return j.State != before
}

// Rejected methods and calls.

// Close needs a pointer to a number.
func (s *State) Close() { *s = Closed }

// Down is recursive.
func (l Level) Down() Level {
	if l == 0 {
		return l
	}
	return (l - 1).Down()
}

// Expression calls a method through its type.
func Expression(s State) bool { return State.CanEdit(s) }

// Shown converts the value to an interface.
func Shown(s State) string { return fmt.Sprint(s) }

type Phase complex128

// Half has a receiver without a model.
func (p Phase) Half() bool { return real(p) > 0.5 }

type ID[T any] uint64

// Valid has a generic receiver.
func (id ID[T]) Valid() bool { return id != 0 }
