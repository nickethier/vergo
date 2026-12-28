package failures

import (
	"errors"
	"fmt"
)

// Alike compares two errors that are not known.
func Alike(a, b error) bool { return a == b }

// Text returns the message, which Vergo models since milestone 130.
func Text(err error) string { return err.Error() }

// Timeout looks for an interface.
func Timeout(err error) bool {
	var t interface{ Timeout() bool }
	return errors.As(err, &t)
}

// Joined wraps a list of errors.
func Joined(a, b error) bool { return errors.Is(errors.Join(a, b), ErrGone) }

// ErrCode is an error of a type that other code can make too.
var ErrCode error = Code(3)

// Equal would need the value: Code(3) == ErrCode.
func Equal(n int32) bool {
	var err error = Code(n)
	return err == ErrCode
}

// Holds looks for a variable and for its type.
func Holds(err error) (Code, bool) {
	var c Code
	errors.As(err, &c)
	return c, err == ErrCode
}

// Match has its own idea of what errors.Is finds.
type Match struct{ N int64 }

func (Match) Error() string   { return "match" }
func (Match) Is(e error) bool { return e == ErrGone }

// Matches would need the Is method.
func Matches(n int64) bool { return errors.Is(Match{n}, ErrGone) }

// Late changes what an error wraps after it became one.
func Late() bool {
	s := &Step{N: 1}
	err := error(s)
	s.Err = ErrGone
	return errors.Is(err, ErrGone)
}

// Branch sets what an error wraps on one path.
func Branch(c bool) bool {
	s := &Step{N: 1}
	if c {
		s.Err = ErrGone
	}
	n, _ := StepOf(s)
	return n == 1 && errors.Is(s, ErrGone)
}

// Cause returns the error inside another one.
func Cause(err error) error {
	var s *Step
	if errors.As(err, &s) && s != nil {
		return s.Err
	}
	return nil
}

// ErrSet can change.
var ErrSet = errors.New("set")

func Reset() { ErrSet = nil }

// Set compares with a variable that can change.
func Set(err error) bool { return errors.Is(err, ErrSet) }

// Loud has an Error method that changes something.
type Loud struct{}

func (Loud) Error() string { shown++; return "loud" }

var shown int

// Shows formats an error whose methods nothing shows.
func Shows(err error, loud bool) error {
	if loud {
		err = Loud{}
	}
	return fmt.Errorf("shows: %w", err)
}

// Swapped wraps two errors. Go keeps them in the order of the arguments, not of
// the text.
func Swapped(a, b error) int32 { return CodeOf(fmt.Errorf("%[2]w and %[1]w", b, a)) }

// Inside formats an Op around an error whose method changes something.
func Inside(err error) error { return fmt.Errorf("inside: %w", &Op{pick(err, Loud{})}) }

func pick(a, b error) error {
	if a != nil {
		return a
	}
	return b
}

// Panics calls the Error method of an Op without an error, which panics. Only
// fmt catches that.
func Panics(err error) error {
	if err == nil {
		err = &Op{}
	}
	return errors.New("panics: " + err.Error())
}

// Endless formats itself.
type Endless struct{ Err error }

func (e *Endless) Error() string {
	var again error = e
	return fmt.Sprintf("endless: %v", again)
}

// Forever formats an error that formats itself.
func Forever(err error) error { return fmt.Errorf("forever: %w", &Endless{err}) }

// Wrong looks for a type whose pointer is the error, so errors.As panics.
func Wrong(err error) string {
	var f Field
	target := any(&f)
	if errors.As(err, target) {
		return f.Name
	}
	return ""
}

// Last keeps the target of errors.As from one pass of a loop to the next.
func Last(errs []error) int32 {
	var c Code
	for _, err := range errs {
		errors.As(err, &c)
	}
	return int32(c)
}
