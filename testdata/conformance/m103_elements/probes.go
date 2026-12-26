// Package elements has structs that hold a slice of other structs, whose pointer
// methods change them.
package elements

// Account is an element of the slice.
type Account struct{ Balance, Moves int }

func (a *Account) Add(n int) { a.Balance += n; a.Moves++ }

// Take leaves the account alone if it holds too little.
func (a *Account) Take(n int) bool {
	if n < 0 || n > a.Balance {
		return false
	}
	a.Balance -= n
	return true
}

func (a *Account) limit() int             { return 8 }
func fee(a *Account, n int)               { a.Balance -= n }
func (a *Account) from(o *Account, n int) { a.Balance += n; o.Balance -= n }
func (a *Account) first(all []Account)    { a.Balance += all[0].Balance }

// Bank holds the accounts.
type Bank struct {
	Accounts []Account
	Log      int
}

// Deposit changes one account.
func (b *Bank) Deposit(i, n int) { b.Accounts[i].Add(n) }

// Withdraw counts what it refuses.
func (b *Bank) Withdraw(i, n int) bool {
	if !b.Accounts[i].Take(n) {
		b.Log++
		return false
	}
	return true
}

// Charge passes the address of an element to a function.
func (b *Bank) Charge(i int) { fee(&b.Accounts[i], 1) }

// Limit panics without an account, although limit does not use it.
func (b *Bank) Limit() int { return b.Accounts[0].limit() }

// Pair keeps the accounts in a variable.
func Pair(x, y int) (int, int) {
	as := make([]Account, 2)
	as[0].Add(x)
	as[1].Add(y)
	as[0].Add(y)
	return as[0].Balance, as[1].Balance
}
