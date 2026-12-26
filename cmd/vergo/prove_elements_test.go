package main

import "testing"

// Pointer methods on elements of a slice in a struct.
const elementsSource = `package pay

type Account struct{ Balance, Moves int }

func (a *Account) Add(n int) { a.Balance += n; a.Moves++ }

func (a *Account) Take(n int) bool {
	if n < 0 || n > a.Balance {
		return false
	}
	a.Balance -= n
	return true
}

type Bank struct {
	Accounts []Account
	Refused  int
}

func (b *Bank) Deposit(i, n int) { b.Accounts[i].Add(n) }

func (b *Bank) Transfer(i, j, n int) bool {
	if !b.Accounts[i].Take(n) {
		b.Refused++
		return false
	}
	b.Accounts[j].Add(n)
	return true
}
`

const elementsTests = `package pay

func RuleOnlyThatAccount(b Bank, i, j, n int) bool {
	if i < 0 || i >= len(b.Accounts) || j < 0 || j >= len(b.Accounts) || i == j {
		return true
	}
	before := b.Accounts[j]
	b.Deposit(i, n)
	return b.Accounts[j] == before
}
func RuleTotalKept(b Bank, i, j, n int) bool {
	if i < 0 || i >= len(b.Accounts) || j < 0 || j >= len(b.Accounts) || i == j {
		return true
	}
	total := b.Accounts[i].Balance + b.Accounts[j].Balance
	b.Transfer(i, j, n)
	return b.Accounts[i].Balance+b.Accounts[j].Balance == total
}
func RuleRefusedKeeps(b Bank, i, j, n int) bool {
	if i < 0 || i >= len(b.Accounts) || j < 0 || j >= len(b.Accounts) {
		return true
	}
	before := b.Accounts[i]
	return b.Transfer(i, j, n) || b.Accounts[i] == before
}
func RuleFalseMovesStay(b Bank, n int) bool {
	if len(b.Accounts) == 0 {
		return true
	}
	moves := b.Accounts[0].Moves
	b.Deposit(0, n)
	return b.Accounts[0].Moves == moves
}
func RuleFalseSameTotal(b Bank, i, j, n int) bool {
	if i < 0 || i >= len(b.Accounts) || j < 0 || j >= len(b.Accounts) {
		return true
	}
	total := b.Accounts[i].Balance + b.Accounts[j].Balance
	b.Transfer(i, j, n)
	return b.Refused == 0 && b.Accounts[i].Balance+b.Accounts[j].Balance == total
}
`

func TestSliceElementRules(t *testing.T) {
	proveRules(t, elementsSource, elementsTests, 5)
}
