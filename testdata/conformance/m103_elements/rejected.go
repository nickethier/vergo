package elements

// In these functions the memory of an element has a second name, the slice that
// holds it may be replaced while a pointer to the element exists, or Go leaves
// the order open.

// Two passes pointers to two elements, which can be the same one.
func (b *Bank) Two(i, j, n int) { b.Accounts[i].from(&b.Accounts[j], n) }

// whole replaces the slice while its receiver points into the old one.
func (a *Account) whole(b *Bank) { b.Accounts = nil; a.Balance = 3 }

func (b *Bank) Whole(i int) { b.Accounts[i].whole(b) }

// Slice also passes the slice with the element.
func (b *Bank) Slice(i int) { b.Accounts[i].first(b.Accounts) }

func (a *Account) replace(all *[]Account) { *all = nil; a.Balance++ }

// Address also passes the address of the field.
func (b *Bank) Address(i int) { b.Accounts[i].replace(&b.Accounts) }

func (a *Account) after(f func()) { f(); a.Balance++ }

// Literal passes a function that replaces the slice.
func (b *Bank) Literal(i int) { b.Accounts[i].after(func() { b.Accounts = nil }) }

func (b *Bank) grow() int  { b.Accounts = append(b.Accounts, Account{}); return len(b.Accounts) }
func (b *Bank) count() int { b.Log++; return b.Log }

// Grown may take the address before or after the append.
func (b *Bank) Grown(i int) { b.Accounts[i].Add(b.grow()) }

// Counted has a call in the index.
func (b *Bank) Counted(n int) { b.Accounts[b.count()].Add(n) }

// Indexed may read the index before or after the call.
func (b *Bank) Indexed() { b.Accounts[b.Log].Add(b.count()) }

func bump(i *int) int { *i++; return *i }

// Bumped may read the variable before or after the call.
func (b *Bank) Bumped(i int) { b.Accounts[i].Add(bump(&i)) }

// Unordered reads the balance in the same expression.
func (b *Bank) Unordered(i, n int) int {
	taken := func(ok bool, left int) int { return left }
	return taken(b.Accounts[i].Take(n), b.Accounts[i].Balance)
}

// Appended keeps the pointer while the slice grows.
func (b *Bank) Appended(i int) {
	a := &b.Accounts[i]
	b.Accounts = append(b.Accounts, Account{})
	a.Add(1)
}

// Value keeps the pointer in a method value.
func (b *Bank) Value(i, n int) {
	add := b.Accounts[i].Add
	b.Accounts = []Account{{}, {}}
	add(n)
}

// Deferred runs the method after the last statement.
func (b *Bank) Deferred(i, n int) { defer b.Accounts[i].Add(n); b.Accounts = nil }

var kept *Account

func (a *Account) keep() { kept = a }

// Kept keeps the pointer after the call.
func (b *Bank) Kept(i int) { b.Accounts[i].keep() }

func (a *Account) move() { a.Balance++; a = &Account{}; a.Balance++ }

// Moved calls a method that sets its receiver to another pointer.
func (b *Bank) Moved(i int) { b.Accounts[i].move() }

// Other reads the element through another variable.
func Other(n int) int {
	as := make([]Account, 1)
	bs := as
	as[0].Add(n)
	return bs[0].Balance
}

// Struct reads it through the slice that the struct was made from.
func Struct(n int) int {
	as := make([]Account, 1)
	b := Bank{Accounts: as}
	b.Accounts[0].Add(n)
	return as[0].Balance
}

// Copy reads it through a copy of the struct.
func Copy(n int) int {
	b := Bank{Accounts: make([]Account, 1)}
	c := b
	b.Accounts[0].Add(n)
	return c.Accounts[0].Balance
}

// Argument changes an element that belongs to the caller.
func Argument(as []Account, n int) { as[0].Add(n) }

// Nested has the slice in an element of another slice.
type Nested struct{ Banks []Bank }

func (n *Nested) Deposit(i, j int) { n.Banks[i].Accounts[j].Add(1) }

// Linked holds pointers, which other code can hold too.
type Linked struct{ Accounts []*Account }

func (l *Linked) Deposit(i int) { l.Accounts[i].Add(1) }

// Node leads from an element back to the slice.
type Node struct {
	N     int
	Owner *Tree
}

type Tree struct{ Nodes []Node }

func (n *Node) clear() { n.Owner.Nodes = nil; n.N++ }

func (t *Tree) Clear(i int) { t.Nodes[i].clear() }
