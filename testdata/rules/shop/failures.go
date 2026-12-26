package shop

import (
	"context"
	"errors"
	"fmt"
	"io/fs"
)

var ErrNoParcel = errors.New("no such parcel")
var ErrDepotClosed = errors.New("the depot is closed")

// FieldError says which field of a form is wrong.
type FieldError struct{ Field string }

func (e *FieldError) Error() string { return "invalid " + e.Field }

// StepError says which step of a delivery failed, and why.
type StepError struct {
	Step string
	Err  error
}

func (e *StepError) Error() string { return "failed to " + e.Step + ": " + e.Err.Error() }
func (e *StepError) Unwrap() error { return e.Err }

// ShouldRetry reports whether it makes sense to try a delivery again.
func ShouldRetry(err error) bool {
	return err != nil && !errors.Is(err, ErrNoParcel) && !errors.Is(err, context.Canceled)
}

// FindParcel fails with an error that wraps ErrNoParcel.
func FindParcel(ids []int, id int) error {
	for _, x := range ids {
		if x == id {
			return nil
		}
	}
	return fmt.Errorf("find %d: %w", id, ErrNoParcel)
}

// ParcelStatus is the HTTP status for a request for a parcel.
func ParcelStatus(ids []int, id int) int {
	err := FindParcel(ids, id)
	switch {
	case err == nil:
		return 200
	case errors.Is(err, ErrNoParcel):
		return 404
	}
	return 500
}

// CheckRecipient fails with a FieldError.
func CheckRecipient(name, street string) error {
	if name == "" {
		return &FieldError{Field: "name"}
	}
	if street == "" {
		return &FieldError{Field: "street"}
	}
	return nil
}

// WrongField returns the field that an error is about, or "".
func WrongField(err error) string {
	var wrong *FieldError
	if errors.As(err, &wrong) {
		return wrong.Field
	}
	return ""
}

// Dispatch says which step failed.
func Dispatch(ids []int, id int, open bool) error {
	if !open {
		return &StepError{Step: "load", Err: ErrDepotClosed}
	}
	if err := FindParcel(ids, id); err != nil {
		return &StepError{Step: "pick", Err: err}
	}
	return nil
}

// HideMissing drops the error for a parcel that is not there. It compares the
// error itself, so it keeps one that wraps ErrNoParcel.
func HideMissing(err error) error {
	if err == ErrNoParcel {
		return nil
	}
	return err
}

// FirstFailure returns the first error of a batch.
func FirstFailure(errs []error) error {
	for _, err := range errs {
		if err != nil {
			return err
		}
	}
	return nil
}

// Attempt is one try to deliver a parcel.
type Attempt struct {
	Parcel int
	Err    error
}

// Lost counts the attempts that failed because there was no parcel.
func Lost(attempts []Attempt) int {
	n := 0
	for _, a := range attempts {
		if errors.Is(a.Err, ErrNoParcel) {
			n++
		}
	}
	return n
}

// LabelMissing reports whether the file with a label is not there.
func LabelMissing(err error) bool { return errors.Is(err, fs.ErrNotExist) }
