package open

import (
	"errors"
	"fmt"
)

// Account is changed through a pointer.
type Account struct {
	balance int64
	owner   string
}

func (a *Account) Take(n int64) bool {
	if n <= 0 || n > a.balance {
		return false
	}
	a.balance -= n
	return true
}

var ErrDebt = errors.New("debt")

// Limit rejects a balance above 1000.
func Limit(balance int64) error {
	if balance > 1000 {
		return errors.New("too much")
	}
	return nil
}

// Open returns nil only with an error.
func Open(balance int64) (*Account, error) {
	if balance < 0 {
		return nil, ErrDebt
	}
	if err := Limit(balance); err != nil {
		return nil, err
	}
	return &Account{balance: balance, owner: "open"}, nil
}

// Spend is a rule about an account that Open made.
func Spend(balance, n int64) bool {
	a, err := Open(balance)
	if err != nil {
		return balance < 0 || balance > 1000
	}
	a.Take(n)
	return a.balance >= 0
}

// Reserve changes the account that it passes on, and wraps the error.
func Reserve(balance, n int64) (*Account, error) {
	a, err := Open(balance)
	if err != nil {
		return nil, fmt.Errorf("reserve: %w", err)
	}
	if !a.Take(n) {
		return a, errors.New("not enough")
	}
	return a, nil
}

// Must panics instead of returning nil.
func Must(balance int64) *Account {
	a, err := Open(balance)
	if err != nil {
		panic("cannot open")
	}
	a.owner = "must"
	return a
}

// Pay opens two accounts. The first stays usable when the second fails.
func Pay(from, to, n int64) (int64, int64) {
	a, err := Open(from)
	if err != nil {
		return -1, -1
	}
	b, err := Open(to)
	if err != nil {
		return a.balance, -1
	}
	if a.Take(n) {
		b.balance += n
	}
	return a.balance, b.balance
}

// Forward returns what another function returned.
func Forward(balance int64) (*Account, error) { return Open(balance) }

// Late returns the pointer and the error without looking at them.
func Late(balance int64) (*Account, *Account, error) {
	a := &Account{balance: balance}
	b, err := Open(balance)
	return a, b, err
}

// Swapped compares nil with the error.
func Swapped(balance int64) int64 {
	if a, err := Open(balance); nil == err {
		return a.balance
	}
	return -1
}

// Works ignores the pointer.
func Works(balance int64) bool { _, err := Open(balance); return err == nil }

func Unchecked(n int64) int64 { a, _ := Open(n); return a.balance }
func Taken(n int64) bool      { a, _ := Open(n); return a.Take(1) }
func Written(n int64)         { a, _ := Open(n); a.balance = 1 }
func Copied(n int64) Account  { a, _ := Open(n); return *a }
func Compared(n int64) bool   { a, _ := Open(n); return a == nil }
func Dropped(n int64) (*Account, error) {
	a, _ := Open(n)
	return a, nil
}
func Lost(n int64) *Account           { a, _ := Open(n); return a }
func Mixed(n int64) (*Account, error) { a, _ := Open(n); return a, Limit(n) }

func Wrong(n int64) int64 {
	a, err := Open(n)
	if err != nil {
		return a.balance
	}
	return 0
}

func Early(n int64) int64 {
	a, err := Open(n)
	b := a.balance
	if err != nil {
		return 0
	}
	return b
}

func Other(n, m int64) int64 {
	a, _ := Open(n)
	if _, err := Open(m); err != nil {
		return 0
	}
	return a.balance
}

func NilNil(n int64) (*Account, error) {
	if n < 0 {
		return nil, nil
	}
	return Open(n)
}

func Maybe(n int64) (*Account, error) {
	err := Limit(n)
	if n < 0 {
		return nil, err
	}
	return Open(n)
}

func Alone(n int64) *Account {
	if n < 0 {
		return nil
	}
	return &Account{balance: n}
}

func First(n int64) (error, *Account) {
	if n < 0 {
		return ErrDebt, nil
	}
	return nil, &Account{balance: n}
}
