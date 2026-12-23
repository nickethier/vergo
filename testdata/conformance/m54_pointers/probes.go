package pointers

// Limits is a part of an account that has a method of its own.
type Limits struct{ low, high int64 }

// Account is changed through a pointer.
type Account struct {
	balance int64
	limits  Limits
	takes   uint8
	closed  bool
	owner   string
}

func (a *Account) Take(n int64) bool {
	if n <= 0 || a.closed || n > a.balance-a.limits.low {
		return false
	}
	a.balance -= n
	a.takes++
	return true
}

func (a *Account) Put(n int64) { a.balance += n }

func (a *Account) Limit(l Limits) (int64, bool) {
	old := a.limits.low
	a.limits = l
	return old, old != l.low
}

func (a *Account) Open() bool { return !a.closed }

func (a *Account) Share(n int64) int64 { return a.balance / n }

func (a *Account) Cut(n int64) { a.balance /= n }

func (a *Account) Drain() {
	for a.balance > 0 {
		a.balance--
	}
}

func (a *Account) Merge(b *Account) { a.balance += b.balance }

func (a *Account) Give(owner string) { a.owner = owner }

func (a Account) Total() int64 { return a.balance + int64(a.takes) }

func owns(a Account, owner string) bool { return a.owner == owner }

// Checked calls a method only where the pointer is not nil.
func Checked(a *Account, n int64) bool {
	return a == nil || a.limits.low < 0 || a.balance < 0 || !a.Take(n) || a.balance >= 0
}

// Move changes two structs, or one when both pointers are the same.
func Move(from, to *Account, n int64) (bool, int64) {
	if from == nil || to == nil {
		return false, -1
	}
	before := to.balance
	if !from.Take(n) {
		return false, from.balance
	}
	to.Put(n)
	return true, to.balance - before
}

// Undo mixes direct stores with calls through another name for the pointer.
func Undo(a *Account, n int64) uint8 {
	if a == nil {
		return 0
	}
	b := a
	b.takes = 254
	a.Take(n)
	old, changed := b.Limit(Limits{low: n})
	if changed {
		a.limits.high = old
	}
	b.Take(1)
	return a.takes
}

// Fresh compares an input with a struct that it makes.
func Fresh(a *Account, n int64) bool {
	b := &Account{balance: n}
	b.Take(1)
	if a == nil {
		a = b
	}
	a.Put(2)
	return b.Open() && a.balance == b.balance
}

// Late panics on a nil pointer after it changed the other struct.
func Late(a, b *Account, n int64) int64 {
	if a == nil {
		return 0
	}
	a.Put(n)
	return b.balance
}

// Ratio calls a method that only reads and can panic.
func Ratio(a *Account, n int64) int64 {
	if a == nil {
		return 0
	}
	a.Put(1)
	return a.Share(n)
}

// Three has three pointers, any of which can be the same.
func Three(a, b, c *Account) int64 {
	if a == nil || b == nil || c == nil {
		return 0
	}
	a.Put(1)
	b.Put(2)
	c.Put(4)
	return a.balance
}

// Value passes what a pointer holds to a method of the struct itself.
func Value(a *Account, n int64) int64 {
	if a == nil {
		return n
	}
	a.Put(n)
	return a.Total()
}

// Hand gives an account to another owner, which the second pointer may see.
func Hand(a, b *Account, owner string) (bool, bool) {
	if a == nil || b == nil {
		return false, owner == ""
	}
	a.Give(owner)
	return owns(*a, owner), owns(*b, owner)
}

func Unchecked(a *Account, n int64) bool { return a.Take(n) }

func Unordered(a, b *Account) int64 {
	if a == nil || b == nil {
		return 0
	}
	return a.balance + taken(b.Take(1))
}

func taken(ok bool) int64 {
	if ok {
		return 1
	}
	return 0
}

func Divided(a *Account, n int64) {
	if a != nil {
		a.Cut(n)
	}
}

func Drained(a *Account) {
	if a != nil {
		a.Drain()
	}
}

func Merged(a, b *Account) {
	if a != nil && b != nil {
		a.Merge(b)
	}
}

func Repeated(a *Account, n int) {
	for i := 0; a != nil && i < n; i++ {
		a.Put(1)
	}
}

func Mixed(a *Account) {
	if a != nil {
		reset(a)
		a.Put(1)
	}
}

func reset(a *Account) { a.balance = 0 }

func Part(a *Account) int64 {
	if a == nil {
		return 0
	}
	return a.limits.Width()
}

func (l *Limits) Width() int64 { return l.high - l.low }
