// Package failures looks at errors as values.
package failures

import (
	"errors"
	"fmt"
	"io"
	"io/fs"
)

var ErrGone = errors.New("gone")
var ErrBusy = errors.New("busy")

// ErrLost wraps ErrGone.
var ErrLost = fmt.Errorf("lost: %w", ErrGone)

// Code is an error that wraps nothing.
type Code int32

func (c Code) Error() string { return "code" }

// Field is an error behind a pointer.
type Field struct {
	Name string
	Line int64
}

func (e *Field) Error() string { return "field " + e.Name }

// Step wraps another error.
type Step struct {
	N   int64
	Err error
}

func (e *Step) Error() string { return "step" }
func (e *Step) Unwrap() error { return e.Err }

// Entry wraps another error, without a pointer.
type Entry struct {
	N   int64
	Err error
}

func (e Entry) Error() string { return "entry" }
func (e Entry) Unwrap() error { return e.Err }

// Op quotes the message of the error that it wraps.
type Op struct{ Err error }

func (e *Op) Error() string { return fmt.Sprintf("op: %v, ", e.Err) + e.Err.Error() }
func (e *Op) Unwrap() error { return e.Err }

// Quoted formats an Op, which calls the Error method of its argument.
func Quoted(err error) bool { return errors.Is(fmt.Errorf("quoted: %w", &Op{err}), ErrGone) }

// Retry asks two questions.
func Retry(err error) bool {
	return err != nil && !errors.Is(err, ErrGone) && !errors.Is(err, io.EOF)
}

// Same compares the error itself.
func Same(err error) bool { return err == ErrGone }

// Switch compares with one variable that wraps another.
func Switch(err error) int64 {
	switch err {
	case nil:
		return 0
	case ErrLost:
		return 1
	case ErrGone:
		return 2
	}
	return 3
}

// Missing looks for a variable of the standard library.
func Missing(err error) bool { return errors.Is(err, fs.ErrNotExist) }

// Lost asks about a variable that another one wraps.
func Lost(err error) (gone, lost bool) {
	return errors.Is(err, ErrGone), errors.Is(err, ErrLost)
}

// CodeOf finds a value.
func CodeOf(err error) int32 {
	var c Code
	if errors.As(err, &c) {
		return int32(c)
	}
	return -1
}

// NameOf finds a pointer, which can be nil.
func NameOf(err error) string {
	var f *Field
	if errors.As(err, &f) {
		return f.Name
	}
	return ""
}

// StepOf finds a type that wraps errors itself.
func StepOf(err error) (int64, bool) {
	s, ok := errors.AsType[*Step](err)
	if ok && s != nil {
		return s.N, errors.Is(err, ErrBusy)
	}
	return -1, ok
}

// Kept shows that errors.As leaves its target alone if it finds nothing.
func Kept(err error) int32 {
	c := Code(7)
	errors.As(err, &c)
	return int32(c)
}

// Direct looks at the error itself, not at what it wraps.
func Direct(err error) int64 {
	switch e := err.(type) {
	case nil:
		return 0
	case Code:
		return int64(e)
	case *Step:
		return -1
	}
	return -2
}

// Wrap keeps what its argument answers.
func Wrap(err error) (bool, bool) {
	w := fmt.Errorf("wrap: %w", err)
	return errors.Is(w, ErrGone), w == ErrGone
}

// Hide formats an error without wrapping it.
func Hide(err error) bool { return errors.Is(fmt.Errorf("hide: %v", err), ErrGone) }

// Both wraps two errors. The first one with a Code wins.
func Both(a, b error) (int32, bool) {
	w := fmt.Errorf("%w and %w", a, b)
	return CodeOf(w), errors.Is(w, ErrGone)
}

func open(n int64) error {
	switch {
	case n < 0:
		return ErrGone
	case n == 0:
		return &Step{N: n, Err: ErrBusy}
	case n == 1:
		return &Step{N: n, Err: Code(5)}
	case n == 2:
		return Entry{n, ErrLost}
	case n == 3:
		return Code(9)
	case n == 4:
		return &Step{N: n}
	}
	return nil
}

// Open asks about errors that open makes.
func Open(n int64) (int32, bool, bool) {
	err := open(n)
	return CodeOf(err), errors.Is(err, ErrGone), errors.Is(err, ErrBusy)
}

// Pass returns its argument.
func Pass(err error, busy bool) error {
	if busy && !errors.Is(err, ErrGone) {
		return ErrBusy
	}
	return err
}

// Try is a struct with an error.
type Try struct {
	N   int64
	Err error
}

// Failed reads a field.
func (t Try) Failed() bool { return t.Err != nil && !errors.Is(t.Err, ErrBusy) }

// Count looks at the errors of a list.
func Count(list []Try) int64 {
	n := int64(0)
	for _, t := range list {
		if errors.Is(t.Err, ErrGone) {
			n++
		}
	}
	return n
}

// First returns the first error of a list.
func First(errs []error) error {
	for _, err := range errs {
		if err != nil {
			return err
		}
	}
	return nil
}

// Path formats errors in a way that Vergo cannot read, but asks nothing.
func Path(err error, format string) bool {
	err = fmt.Errorf(format, err, fs.ErrExist)
	return err != nil
}

// Sum adds the codes in a list of errors.
func Sum(errs []error) int32 {
	n := int32(0)
	for _, err := range errs {
		var c Code
		if errors.As(err, &c) {
			n += int32(c)
		}
	}
	return n
}
