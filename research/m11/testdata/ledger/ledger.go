// Package ledger is copied into the temporary module by replay.py.
package ledger

import "github.com/nickethier/vergo/ledger/arithmetic"

type Balances []arithmetic.Units

func (b Balances) Credit(account int, delta arithmetic.Units) arithmetic.Units {
	before := b[account]
	b[account] += delta
	return before
}

func Deposit(b Balances, account int, delta arithmetic.Units) arithmetic.Units {
	before := b[account]
	b[account] = arithmetic.Add(before, delta)
	return before
}
