package main

import "testing"

const errorSource = `package fetch

import (
	"errors"
	"fmt"
	"io"
)

var ErrNotFound = errors.New("not found")
var ErrDenied = errors.New("denied")

// StatusError carries a value.
type StatusError struct{ Code int }

func (e *StatusError) Error() string { return "status" }

// OpError wraps another error.
type OpError struct {
	Op  string
	Err error
}

func (e *OpError) Error() string { return e.Op + ": " + e.Err.Error() }
func (e *OpError) Unwrap() error { return e.Err }

func Retry(err error) bool {
	var s *StatusError
	if errors.As(err, &s) {
		return s != nil && s.Code >= 500
	}
	return err != nil && !errors.Is(err, ErrNotFound) && !errors.Is(err, ErrDenied)
}

func Get(n int) error {
	switch {
	case n < 0:
		return ErrNotFound
	case n == 0:
		return &OpError{Op: "get", Err: ErrDenied}
	case n < 600:
		return &StatusError{Code: n}
	}
	return nil
}

func Load(n int) error {
	if err := Get(n); err != nil {
		return fmt.Errorf("load %d: %w", n, err)
	}
	return nil
}

func Ignore(err error) error {
	if errors.Is(err, io.EOF) {
		return nil
	}
	return err
}

type Result struct {
	N   int
	Err error
}

func (r Result) Missing() bool { return errors.Is(r.Err, ErrNotFound) }

func Failures(rs []Result) int {
	n := 0
	for _, r := range rs {
		if r.Err != nil {
			n++
		}
	}
	return n
}
`

const errorTests = `package fetch

import (
	"errors"
	"fmt"
	"io"
)

func RuleRetryNil(err error) bool         { return err != nil || !Retry(err) }
func RuleRetryWrapped(err error) bool     { return Retry(fmt.Errorf("again: %w", err)) == Retry(err) || err == nil }
func RuleRetryNotFound(n int) bool        { return n >= 0 || !Retry(Load(n)) }
func RuleRetryCode(n int) bool            { return n < 1 || n >= 600 || Retry(Load(n)) == (n >= 500) }
func RuleLoadFails(n int) bool            { return (Load(n) == nil) == (Get(n) == nil) }
func RuleLoadDenied(n int) bool           { return errors.Is(Load(n), ErrDenied) == (n == 0) }
func RuleLoadWraps(n int) bool            { return Load(n) != ErrNotFound }
func RuleLoadCode(n int) bool {
	var s *StatusError
	return !errors.As(Load(n), &s) || s != nil && s.Code == n
}
func RuleOpKept(op string) bool {
	var e *OpError
	err := error(&OpError{Op: op, Err: ErrDenied})
	return errors.As(err, &e) && e.Op == op && errors.Is(err, ErrDenied)
}
func RuleOpWrapped(op string) bool {
	return errors.Is(fmt.Errorf("open: %w", &OpError{Op: op, Err: ErrDenied}), ErrDenied)
}
func RuleIgnoreEOF(err error) bool     { return !errors.Is(Ignore(err), io.EOF) }
func RuleIgnoreOthers(err error) bool  { return errors.Is(err, io.EOF) || errors.Is(Ignore(err), ErrDenied) == errors.Is(err, ErrDenied) }
func RuleMissing(n int) bool           { return Result{Err: Get(n)}.Missing() == (n < 0) }
func RuleFailures(rs []Result) bool    { n := Failures(rs); return 0 <= n && n <= len(rs) }

func RuleFalseSame(err error) bool     { return !errors.Is(err, ErrDenied) || err == ErrDenied }
func RuleFalseRetry(err error) bool    { return err == nil || Retry(err) }
func RuleFalseIgnore(err error) bool   { return (Ignore(err) == nil) == (err == nil) }
func RuleFalseHidden(n int) bool       { return errors.Is(fmt.Errorf("load: %v", Get(n)), ErrNotFound) == (n < 0) }
`

func TestErrorRules(t *testing.T) {
	proveRules(t, errorSource, errorTests, 18)
}
