package elements

import "testing"

// TestNames shows why the rejected functions need another model: a pointer to an
// element stays where it is, and every name for the memory sees a change.
func TestNames(t *testing.T) {
	bank := func() *Bank { return &Bank{Accounts: []Account{{Balance: 5}, {Balance: 1}}} }
	b := bank()
	b.Two(0, 0, 3)
	if b.Accounts[0].Balance != 5 {
		t.Error("two pointers to one element")
	}
	b = bank()
	old := b.Accounts
	b.Whole(0)
	if b.Accounts != nil || old[0].Balance != 3 {
		t.Error("the method writes to the slice that the bank held before")
	}
	b = bank()
	old = b.Accounts
	b.Value(0, 2)
	if b.Accounts[0].Balance != 0 || old[0].Balance != 7 {
		t.Error("a method value keeps its receiver")
	}
	b = bank()
	b.Slice(1)
	if b.Accounts[1].Balance != 6 {
		t.Error("the slice shows the balance")
	}
	if Other(4) != 4 || Struct(4) != 4 || Copy(4) != 4 {
		t.Error("another name does not show the change")
	}
	as := []Account{{}}
	Argument(as, 2)
	if as[0].Balance != 2 {
		t.Error("the caller does not see the change")
	}
}
