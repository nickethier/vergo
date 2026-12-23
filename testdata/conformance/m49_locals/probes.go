package locals

import "math"

// Account is changed through a pointer. Used counts by slot.
type Account struct {
	balance int64
	used    [2]uint16
	owner   string
}

func (a *Account) Take(n int64) bool {
	if n <= 0 || n > a.balance {
		return false
	}
	a.balance -= n
	return true
}

// Pay takes n and a fee, or changes nothing.
func (a *Account) Pay(n, fee int64) bool {
	if n < 0 || fee < 0 || n > a.balance || fee > a.balance-n {
		return false
	}
	a.balance -= n + fee
	return true
}

func (a *Account) Balance() int64 { return a.balance }

// Mark panics when slot is not 0 or 1.
func (a *Account) Mark(slot int) { a.used[slot]++ }

func (a *Account) Clear() {
	for i := range a.used {
		a.used[i] = 0
	}
}

func (a *Account) Merge(b *Account) { a.balance += b.balance }

// Spend builds a struct, and takes from it twice.
func Spend(balance, n, m int64) (int64, bool) {
	a := Account{balance: balance}
	a.Take(n)
	ok := a.Take(m)
	return a.Balance(), ok
}

// Move changes two structs that it received by value.
func Move(from, to Account, n int64) (int64, int64) {
	if to.balance > math.MaxInt64-n || !from.Take(n) {
		return from.balance, to.balance
	}
	to.balance += n
	to.Mark(0)
	return from.balance, to.balance + int64(to.used[0])
}

// Slot marks a struct through a second name for its address.
func Slot(a Account, slot int) uint16 {
	b := &a
	b.Mark(slot)
	b.used[1] += 2
	a.Mark(slot)
	return a.used[slot]
}

// Copy changes a copy and leaves the original alone.
func Copy(a Account, n int64) (int64, int64) {
	b := a
	b.Take(n)
	return a.Balance(), b.Balance()
}

// Ordered reads fields next to changing calls where Go fixes the order.
func Ordered(balance, n int64) bool {
	a := &Account{balance: balance}
	before := a.balance
	return !a.Take(n) || a.balance == before-n && a.Take(a.balance) == (before > n)
}

// Settle branches on what a method returns.
func Settle(a Account, n, fee int64) int64 {
	if !a.Pay(n, fee) {
		a.Mark(1)
		return int64(a.used[1])
	}
	return a.balance
}

// Through calls a function that has a local struct of its own.
func Through(n int64) int64 {
	left, ok := Spend(100, n, 1)
	if !ok {
		return -1
	}
	return left
}

var kept *Account

func Unordered(a Account, n int64) (int64, bool) { return a.balance, a.Take(n) }
func Kept(a Account, n int64) bool               { kept = &a; return a.Take(n) }
func Returned(a Account, n int64) *Account       { a.Take(n); return &a }
func Second(a, b Account) int64                  { a.Merge(&b); return a.balance }
func Self(a Account) int64                       { a.Merge(&a); return a.balance }
func Cleared(a Account) uint16                   { a.Clear(); return a.used[0] }

func Field(a Account, n int64) bool {
	p := &a.balance
	*p++
	helper(p)
	return a.Take(n)
}

func helper(p *int64) { *p = 0 }

func Either(a, b Account, first bool) int64 {
	p := &a
	if first {
		p = &b
	}
	p.Take(1)
	return a.balance
}

func Looped(a Account, n int) int64 {
	for range n {
		a.Take(1)
	}
	return a.balance
}

func Deferred(a Account) int64 {
	defer a.Take(1)
	return a.balance
}

func Captured(a Account) int64 {
	take := func() { a.Take(1) }
	take()
	return a.balance
}

func Mapped(a Account, n int64) int64 {
	a.Take(n)
	m := map[int64]int64{1: a.balance}
	a.Take(n)
	return m[1]
}
