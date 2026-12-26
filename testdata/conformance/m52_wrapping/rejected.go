package bank

import (
	"errors"
	"fmt"
	"time"
)

// Counted shows why arguments matter: formatting it changes a variable.
type Counted int

var formatted int

func (c Counted) Error() string { formatted++; return "counted" }

func Counts(c Counted) error { return fmt.Errorf("wrapped: %w", c) }

// Endless would never return.
type Endless int

func (e Endless) String() string {
	for {
	}
}

func Hangs(e Endless) error { return fmt.Errorf("value %v", e) }

type pair struct {
	n int
	e Endless
}

func Nested(n int) error { return fmt.Errorf("value %v", pair{n: n}) }

// Itself formats its own receiver without end.
type Itself int

func (i Itself) String() string { return describe(i) }

func describe(i Itself) string {
	if fmt.Errorf("%v", i) != nil {
		return "a"
	}
	return "b"
}

func Recurses(i Itself) error { return fmt.Errorf("value %v", i) }

type custom int

func (c custom) Format(s fmt.State, verb rune) { formatted++ }

func Formats(n int) error { return fmt.Errorf("value %v", custom(n)) }

func Waits(d time.Duration) error { return fmt.Errorf("waited %v", d) }

type failure struct{}

func (failure) Error() string { formatted++; return "failure" }

// Other wraps an error that neither errors.New nor fmt.Errorf made.
func Other() error {
	var err error = failure{}
	return fmt.Errorf("wrapped: %w", err)
}

func Passed(args []any) error { return fmt.Errorf("values %v", args...) }

// Order reads the counter while another argument changes it.
type Counter struct{ N int64 }

func (c *Counter) next() int64  { c.N++; return c.N }
func (c *Counter) Order() error { return fmt.Errorf("%d %d", c.N, c.next()) }

// None of these variables is sure to hold an error.
var (
	errCleared = errors.New("cleared")
	errGeneric = errors.New("generic")
	errAddress = errors.New("address")
	errLiteral = errors.New("literal")
	errInit    = errors.New("init")
	errNever   error
	errAlias         = errCleared
	errOwn     error = failure{}
)

func Clear() { errCleared = nil }

type box[T any] struct{ value T }

func (b box[T]) clear() { errGeneric = nil }

func address() *error { return &errAddress }

var _ = func() { errLiteral = nil }

func init() { errInit = nil }

func ReadCleared() error { return errCleared }
func ReadGeneric() error { return errGeneric }
func ReadAddress() error { return errAddress }
func ReadLiteral() error { return errLiteral }
func ReadInit() error    { return errInit }
func ReadNever() error   { return errNever }
func ReadAlias() error   { return errAlias }
func ReadOwn() error     { return errOwn }

// Is compares with an error variable, which Vergo models since milestone 100.
func Is(p int) bool { return validPort(p) == errClosed }
