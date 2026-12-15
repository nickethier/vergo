package ledger

import "example.org/vergo/conformance/m11/ledger/arithmetic"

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
