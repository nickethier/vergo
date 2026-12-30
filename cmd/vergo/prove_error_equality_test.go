package main

import (
	"strings"
	"testing"
)

const comparedErrors = `package pay

import (
	"errors"
	"fmt"
)

type Session struct{ ID, User string }

type Store interface{ Find(id string) (Session, error) }

var ErrEmpty = errors.New("empty")

type Manager struct{ Store Store }

func (m Manager) Load(id string) (Session, error) {
	if id == "" {
		return Session{}, ErrEmpty
	}
	return m.Store.Find(id)
}

func (m Manager) Wrapped(id string) (Session, error) {
	s, err := m.Load(id)
	if err != nil {
		return Session{}, fmt.Errorf("load: %w", err)
	}
	return s, nil
}

// Failing is a store for the rules.
type Failing struct{ Err error }

func (f Failing) Find(string) (Session, error) { return Session{}, f.Err }

type Code int32

func (Code) Error() string { return "code" }

type Name string

func (Name) Error() string { return "name" }

func Check(n int32) error {
	if n > 9 {
		return Code(n)
	}
	return nil
}

func Fresh() error { return errors.New("boom") }

func Last(m Manager, ids []string) (err error) {
	for _, id := range ids {
		_, err = m.Load(id)
	}
	return err
}
`

const comparedErrorRules = `package pay

import (
	"errors"
	"fmt"
)

func RuleComesBack(id string) bool {
	boom := errors.New("boom")
	_, err := Manager{Failing{boom}}.Load(id)
	return id == "" && err == ErrEmpty || err == boom
}
func RuleFormatted(id string, n int) bool {
	boom := fmt.Errorf("boom %d", n)
	_, err := Manager{Failing{boom}}.Load("a" + id)
	return err == boom
}
func RuleWrapped(id string) bool {
	boom := errors.New("boom")
	_, err := Manager{Failing{boom}}.Wrapped(id)
	return err != boom
}
func RuleTwo(id string) bool {
	a, b := errors.New("boom"), errors.New("boom")
	_, err := Manager{Failing{a}}.Load(id)
	return a != b && err != b && a != Fresh()
}
func RuleText(id, text string) bool {
	boom := errors.New(text)
	_, err := Manager{Failing{boom}}.Load("a" + id)
	return err == boom && err.Error() == text
}
func RuleCode(n, m int32) bool { return (Check(n) == error(Code(m))) == (n == m && n > 9) }
func RuleName(s string, err error) bool {
	if err != Name(s) {
		return true
	}
	n, ok := err.(Name)
	return ok && string(n) == s
}
func RuleKnown(id string, err error) bool {
	if err != ErrEmpty && err != nil {
		return true
	}
	_, got := Manager{Failing{err}}.Load("a" + id)
	return got == err
}

func RuleFalseComesBack(id string) bool {
	boom := errors.New("boom")
	_, err := Manager{Failing{boom}}.Load(id)
	return err == boom
}
func RuleFalseWrapped(id string) bool {
	boom := errors.New("boom")
	_, err := Manager{Failing{boom}}.Wrapped("a" + id)
	return err == boom
}
func RuleFalseTwo(x int) bool    { a, b := errors.New("boom"), errors.New("boom"); return a == b }
func RuleFalseFresh(x int) bool  { a := errors.New("boom"); return a == Fresh() }
func RuleFalseInput(e error) bool { return e == errors.New("boom") }
func RuleFalseLast(ids []string) bool {
	boom := errors.New("boom")
	return Last(Manager{Failing{boom}}, ids) == boom
}

// The store may return any error.
func RuleFalseStore(m Manager, id string) bool { _, err := m.Load(id); return err != Code(3) }
func RuleFalseCode(n, m int32) bool            { return error(Code(n)) == error(Code(m)) }
func RuleFalseInputCode(n int32, e error) bool { return e != Code(n) }
func RuleFalseKinds(n int32, s string) bool    { return error(Code(n)) == error(Name(s)) }
`

func TestErrorEqualityRules(t *testing.T) {
	proveRules(t, comparedErrors, comparedErrorRules, strings.Count(comparedErrorRules, "\nfunc Rule"))
}

func TestOutsideErrorRules(t *testing.T) {
	proveRules(t, comparedErrors, `package pay
import "errors"
func RuleReturned(id string, e error) bool {
 _, got := (Manager{Failing{e}}).Load(id)
 return id == "" && got == ErrEmpty || id != "" && got == e
}
func RuleGuarded(e error) bool {
 if e == nil || e == errors.ErrUnsupported { return true }
 _, got := (Manager{Failing{e}}).Load("a")
 return got == e
}
func RuleFalseEqual(a,b error) bool { return a == b }
func RuleFalseDistinct(a,b error) bool { return a == nil || b == nil || a != b }
`, 4)
}
