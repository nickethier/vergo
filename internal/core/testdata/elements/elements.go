// Package elements calls pointer methods on elements of a slice of structs.
package elements

type Limits struct {
	Most int
	Hits int
}

func (l *Limits) allow(n int) bool {
	if n > l.Most {
		l.Hits++
		return false
	}
	return true
}

type Account struct {
	Balance int
	Moves   uint8
	Limits
	Day Limits
}

func (a *Account) Add(n int) { a.Balance += n; a.Moves++ }

func (a *Account) Take(n int) bool {
	if n < 0 || n > a.Balance {
		return false
	}
	a.Add(-n)
	return true
}

func (a *Account) Draw(n int) int {
	if !a.Take(n) {
		return 0
	}
	return n
}

func (a *Account) Get() int      { return a.Balance }
func (a *Account) Limit() int    { return 8 }
func (a *Account) Reset()        { *a = Account{Balance: a.Balance} }
func (a *Account) Present() bool { return a != nil }
func (a *Account) Spend(n int) bool {
	return a.Day.allow(n) && a.allow(n) && a.Take(n)
}
func (a *Account) Code(n int) { a.Moves++; a.Balance += int("abc"[n]) }
func (a Account) Twice() int  { return 2 * a.Balance }

func pay(n int, a *Account) int { a.Add(n); return a.Twice() }

type Bank struct {
	accounts []Account
	Last     int
	at       uint8
}

func open(a, b int) *Bank {
	return &Bank{accounts: []Account{{Balance: a, Limits: Limits{Most: 2}}, {Balance: b, Moves: 255, Day: Limits{Most: 5}}, {}}, at: 1}
}

func (b *Bank) deposit(i, n int) { b.accounts[i].Add(n); b.Last = i }

func (b *Bank) withdraw(i, n int) bool {
	b.Last = -1
	if !b.accounts[i].Take(n) {
		return false
	}
	b.Last = i
	return true
}

// Region holds a bank in a field.
type Region struct {
	Name string
	bank Bank
}

func (r *Region) deposit(i, n int) { r.bank.accounts[r.bank.at].Add(1); r.bank.deposit(i, n) }

func Deposited(a, i, n int) []Account { b := open(a, 3); b.deposit(i, n); return b.accounts }

func Withdrawn(a, i, n int) (bool, []Account, int) {
	b := open(a, 3)
	ok := b.withdraw(i, n)
	return ok, b.accounts, b.Last
}

// Transferred uses the elements i and j one after the other. They can be the same.
func Transferred(i, j, n int) (bool, []Account) {
	b := open(5, 3)
	if !b.accounts[i].Take(n) {
		return false, b.accounts
	}
	b.accounts[j].Add(n)
	return true, b.accounts
}

// Moved calls one method in the argument of the other.
func Moved(i, j, n int) []Account {
	b := open(5, 3)
	b.accounts[j].Add(b.accounts[i].Draw(n))
	return b.accounts
}

// Limited checks the index although the method does not use its receiver.
func Limited(i int) (int, bool) {
	b := open(1, 2)
	n := b.accounts[i].Limit()
	return n, b.accounts[i+1].Present()
}

func Reset(a, i int) []Account { b := open(a, 3); b.accounts[i].Reset(); return b.accounts }

// Spent calls methods of an embedded struct and of a field in the element.
func Spent(i, n int) (bool, bool, []Account) {
	b := open(5, 9)
	x := b.accounts[i].Spend(n)
	y := b.accounts[i].Day.allow(n + 1)
	b.accounts[0].allow(n)
	return x, y, b.accounts
}

// Paid passes the address of an element as the second argument.
func Paid(i, n int) (int, []Account) {
	b := open(5, 3)
	x := pay(n, &b.accounts[i])
	return x, b.accounts
}

// Coded panics in the called method if n is no index of its text.
func Coded(i, n int) []Account { b := open(7, -7); b.accounts[i].Code(n); return b.accounts }

func (b *Bank) follow(i, n int) int {
	w := b.accounts
	b.accounts[i].Add(n)
	return w[i].Balance
}

// Followed reads through another name for the slice that the struct holds.
func Followed(i, n int) int { b := open(5, 3); return b.follow(i, n) }

// Before copies the element before the call.
func Before(i, n int) (int, int) {
	b := open(5, 3)
	old := b.accounts[i]
	b.accounts[i].Add(n)
	return old.Balance, b.accounts[i].Balance
}

// Replaced gives the field another slice between two calls.
func Replaced(i, n int) (int, []Account) {
	b := open(5, 3)
	b.accounts[i].Add(n)
	x := b.accounts[i].Get()
	b.accounts = append([]Account{{Balance: n}}, Account{})
	b.accounts[i].Add(1)
	return x, b.accounts
}

// Indexed has an index of another type, one from the struct, and constants.
func Indexed(k uint8, n int) []Account {
	b := open(5, 3)
	b.accounts[k].Add(n)
	b.accounts[b.at].Add(b.accounts[0].Balance)
	b.accounts[len(b.accounts)-1].Add(int(k) + 10)
	const last = 'a' - 95
	b.accounts[last].Add(100)
	return b.accounts
}

func Region2(i, n int) []Account {
	r := Region{Name: "eu", bank: *open(5, 3)}
	r.deposit(i, n)
	r.bank.accounts[0].Add(n)
	return r.bank.accounts
}

// Local has the slice in a variable.
func Local(i, n int) []Account {
	xs := make([]Account, 3)
	xs[1].Add(n)
	xs[1].Balance *= 2
	if xs[i].Take(2) {
		xs[0].Moves = 7
	}
	xs[i].Moves++
	return xs
}

// Grown appends between the calls.
func Grown(i, n int) ([]Account, int) {
	var xs []Account
	xs = append(xs, Account{Balance: n})
	xs[0].Add(1)
	xs = append(xs, Account{Balance: 4})
	xs[i].Add(n)
	return xs, len(xs)
}

// Each calls a method in each pass of a loop.
func Each(n int) []Account {
	xs := []Account{{Balance: 1}, {Balance: 2}, {Balance: 9}}
	for i := range xs {
		xs[i].Add(n * i)
		if !xs[i].Take(2) {
			break
		}
	}
	return xs
}

// Total reads through a method with a pointer receiver.
func Total(n int) (sum int) {
	b := open(n, 4)
	for i := range b.accounts {
		sum += b.accounts[i].Get()
	}
	return sum
}

// Swapped changes one element, exchanges two, and changes it at its new place.
func Swapped(i, j, n int) []Account {
	b := open(5, 3)
	b.accounts[i].Add(n)
	b.accounts[i], b.accounts[j] = b.accounts[j], b.accounts[i]
	b.accounts[j].Add(1)
	return b.accounts
}

// Empty has no elements at all.
func Empty(i int) int { var b Bank; b.accounts[i].Add(1); return 1 }

func each(n int, f func(int)) {
	for i := range n {
		f(i)
	}
}

// Closed calls the method in a function literal.
func Closed(n int) []Account {
	xs := make([]Account, 2)
	each(n, func(i int) { xs[i].Add(i + 1) })
	return xs
}

// Vault has code for every type of label, so its types do not say what a label
// leads to.
type Vault[T any] struct {
	accounts []Account
	label    T
}

func (v *Vault[T]) Deposit(i, n int) { v.accounts[i].Add(n) }

func Vaulted(i, n int) int {
	v := &Vault[*int]{accounts: open(5, 3).accounts}
	v.Deposit(i, n)
	return v.accounts[0].Get()
}
