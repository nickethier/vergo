package errortexts

import (
	"errors"
	"fmt"
)

// These functions compare errors of which a path knows one: a value of a basic
// type, nil or a package variable.

type level int8

func (level) Error() string { return "level" }

type label string

func (l label) Error() string { return "label " + string(l) }

var errLow = errors.New("low")

func pick(n int, s string) error {
	switch n & 7 {
	case 0:
		return nil
	case 1, 2:
		return level(n)
	case 3, 4:
		return label(s)
	case 5:
		return errLow
	case 6:
		return fmt.Errorf("pick: %w", errLow)
	}
	return errors.New(s)
}

func EqualLevel(n int, s string, m int8) bool { return pick(n, s) == error(level(m)) }
func EqualLabel(n int, s, t string) bool      { return error(label(t)) == pick(n, s) }
func OtherLabel(n int, s, t string) bool      { return pick(n, s) != error(label(t)) }
func EqualBoth(n, m int, s string) (string, bool) {
	a := pick(n, s)
	switch a {
	case nil, errLow:
		return "known", a == pick(m, s)
	}
	if l, ok := a.(level); ok {
		return "level", a == pick(m, s) || int8(l) > 100
	}
	return "", false
}
func EqualPath(n int, s string) (string, bool) {
	got, other := pick(n, s), pick(n+1, s)
	var want error
	if s == "" {
		return "nil", got == want
	} else if s[0] > 'm' {
		want = label(s)
		return "label", want == got
	}
	want = level(1)
	return "level", got == want || other != want
}
func EqualKinds(n int8, s string) bool { return error(level(n)) == error(label(s)) }
