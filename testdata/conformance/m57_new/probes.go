package fresh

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

// Mark panics when slot is not 0 or 1.
func (a *Account) Mark(slot int) { a.used[slot]++ }

func (a *Account) Merge(b *Account) { a.balance += b.balance }

// New makes an account that is never in debt.
func New(balance int64) *Account {
	if balance < 0 {
		return new(Account)
	}
	return &Account{balance: balance, owner: "new"}
}

// Open changes the account before it returns it, and panics on a bad slot.
func Open(balance int64, slot int) *Account {
	a := New(balance)
	a.Take(1)
	a.Mark(slot)
	a.used[1] += 2
	return a
}

// Spend is a rule about an account that New made.
func Spend(balance, n int64) bool {
	a := New(balance)
	a.Take(n)
	return a.balance >= 0
}

// Split makes two accounts and says whether the first can pay.
func Split(balance, n int64) (*Account, *Account, bool) {
	a, b := New(balance), New(balance)
	ok := a.Take(n)
	return a, b, ok
}

// Apart changes one of the accounts that Split made.
func Apart(balance, n int64) (int64, int64) {
	a, b, ok := Split(balance, n)
	if ok {
		b.balance = 7
		b.Take(2)
	}
	return a.balance, b.balance
}

// Forward returns what another function made.
func Forward(balance, n int64) (*Account, *Account, bool) { return Split(balance, n) }

// With returns a changed copy.
func (a Account) With(balance int64) *Account {
	a.balance = balance
	return &a
}

// Copied changes the copy and leaves the original alone.
func Copied(balance, n int64) (int64, int64) {
	a := New(balance)
	b := a.With(n)
	b.Mark(0)
	b.balance -= int64(b.used[0])
	return a.balance, b.balance
}

// Buffer keeps the slice that it is given.
type Buffer struct {
	data []uint64
	n    int
}

func Wrap(data []uint64) *Buffer { return &Buffer{data: data, n: len(data)} }

// First reads through a buffer that another function made.
func First(data []uint64) uint64 {
	b := Wrap(data)
	if b.n == 0 {
		return 0
	}
	return b.data[0]
}

var kept *Account

type maker interface{ With(int64) *Account }

type tagged struct {
	Account
	tags map[string]int
}

func Kept(n int64) *Account                  { a := New(n); kept = a; return a }
func Global() *Account                       { return kept }
func Given(a *Account) *Account              { return a }
func Twice(n int64) (*Account, *Account)     { a := New(n); return a, a }
func Compared(n int64) bool                  { return New(n) == New(n) }
func Tested(n int64) bool                    { return New(n) != nil }
func Second(n int64) int64                   { a := New(n); a.Merge(New(1)); return a.balance }
func Part(n int64) *int64                    { a := New(n); return &a.balance }
func Unordered(n int64) (int64, bool)        { a := New(n); return a.balance, a.Take(1) }
func Boxed(n int64) maker                    { return New(n) }
func Tagged() *tagged                        { return &tagged{tags: map[string]int{}} }
func Called(make func(int64) *Account) int64 { return make(1).balance }
func Applied() int64                         { return Called(New) }
func Beside(a *Account, n int64) int64       { return a.balance + New(n).balance }
func (a *Account) Clone() *Account           { b := *a; return &b }

func Maybe(n int64) *Account {
	if n < 0 {
		return nil
	}
	return New(n)
}

func Either(n int64) *Account {
	a := New(n)
	if n > 5 {
		a = New(5)
	}
	return a
}

func Filled(n int) *Account {
	a := New(0)
	for range n {
		a.balance++
	}
	return a
}

func Looped(n int64) int64 {
	var total int64
	for i := range n {
		total += New(i).balance
	}
	return total
}

func Deferred(n int64) (a *Account) {
	a = New(n)
	defer func() { a.balance = 9 }()
	return a
}

func Captured(n int64) *Account {
	a := New(n)
	take := func() { a.Take(1) }
	take()
	return a
}

func Dispatched(n int64) int64 {
	var m maker = Account{}
	return m.With(n).balance
}
