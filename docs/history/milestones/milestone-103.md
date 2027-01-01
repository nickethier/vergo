# Milestone 103 — Pointer methods on slice elements, and more proofs
Historical, not current behavior.

[Go functions](../../../testdata/conformance/m103_elements/probes.go) · [Rejected functions](../../../testdata/conformance/m103_elements/rejected.go) · [Contracts and proofs](../../../testdata/conformance/m103_elements/verify/) · [Conformance suite](../../../testdata/conformance/m103_elements/suite.yaml) · [Calls](../../../internal/core/slice_elements.go) · [Differential test](../../../internal/core/slice_elements_test.go) · [Rules](../../../testdata/rules/shop/tellers_test.go)

A struct often holds a slice of other structs, and works on one of them through its methods:

```go
func (b *Bank) Withdraw(i, n int) bool {
	if !b.Accounts[i].Take(n) { // may change b.Accounts[i]
		b.Log++
		return false
	}
	return true
}
```

[Milestone 95](milestone-95.md) follows a direct write such as `b.Accounts[i].Balance -= n`, and [Milestone 97](milestone-97.md) a method call on a struct in a field. Vergo rejected this call, because `Take` gets a pointer to an element of a slice. It now follows it.

The slice can also be in a local variable, if the function made it. A function can get the address of the element, as in `fee(&b.Accounts[i], 1)`, and the method can belong to a field of the element.

## What the proofs establish

* **Deposit** adds to one account and leaves the others alone. An index without an account panics.
* **Withdraw** takes the money and returns true if the account holds enough. Otherwise it changes no account and counts the refusal.
* **Charge** passes the address of an element to a function, which changes only that account.
* **Pair** calls the method on two elements of a slice in its own variable. Neither changes the other.

The contracts cover linux/386 and linux/amd64.

## The model

The called method is copied, as in Milestone 97. The copy gets the outer struct and the index in place of the pointer. For `func (a *Account) Add(n int) { a.Balance += n; a.Moves++ }` it is

```go
func Add(owner *Bank, at int, n int) {
	_ = &owner.Accounts[at]
	owner.Accounts[at].Balance += n
	owner.Accounts[at].Moves++
}
```

The writes are now those of Milestone 95: the model puts a new element into the list, and gives the field the new list.

A slice in a local variable has no outer struct. The copy of the function moves it to one, as it does for [variables that a function literal changes](milestone-94.md), and lends that struct.

## Why this is sound

The copy is ordinary Go, so all checks for writes, lent structs, shared memory and panics apply to it. What remains is whether `owner.Accounts[at]` is the element that Go's pointer leads to, during the whole call.

* **The index** is a parameter of the copy, which nothing changes.
* **The slice in the field** must stay the same. The copy has no other way to the outer struct: a call that also gets the struct, the address of the field, a second pointer into it, a function or an interface is rejected. So is an element that can lead back to the slice through a pointer of its own.
* **The first statement** checks the outer pointer and the index. Go takes the address before the call, and panics even if the method never uses its receiver.
* **Order.** Go does not say if it takes the address before or after it calls the functions in the arguments. That makes no difference if they only change elements, as in `b.Accounts[j].Add(b.Accounts[i].Draw(n))`. A call that could replace the slice is rejected, and so is an index that calls a function or that could change.
* **Other names.** After the call, another slice that may share the memory cannot be read. This is the check from Milestone 95.

If a panic stops the method halfway, the model does not describe the fields, as before.

## Model boundary

| Probe | Use |
|---|---|
| Bank.Two | Pointers to two elements in one call, which can be the same element |
| Bank.Whole, Bank.Address, Bank.Literal | A call that also gets the struct, the field or a function that replaces the slice |
| Bank.Slice | A call that also gets the slice and reads it after a write |
| Tree.Clear | An element with a pointer back to the struct |
| Bank.Grown, Bank.Indexed, Bank.Bumped, Bank.Unordered | A result that depends on an order that Go leaves open |
| Bank.Counted | A call in the index |
| Bank.Appended, Bank.Value, Bank.Deferred, Bank.Kept | A pointer or method value that is kept in a variable, or used after the statement |
| Bank.Moved | A method that sets its receiver to another pointer |
| Other, Struct, Copy | A read through another name for the slice after the call |
| Argument | A change to a slice that the function got as an argument |
| Nested.Deposit, Linked.Deposit | A slice in an element of another slice, and elements that are pointers |

Some of these are harmless Go, such as a pointer that is kept in a variable while nothing replaces the slice. Vergo also rejects a call in the index when that call changes nothing. In both cases a variable for the index is enough.

A method with a pointer receiver that only reads can be called on an element of an argument. A change to such an element is rejected, as it is without a method, because the model would not show it to the caller.

## Rules

`vergo verify` proves these rules:

```go
func RulePayInOnlyThatPurse(b Branch, i, other, cents int) bool {
	if i < 0 || i >= len(b.Purses) || other < 0 || other >= len(b.Purses) || other == i {
		return true
	}
	before := b.Purses[other]
	b.PayIn(i, cents)
	return b.Purses[other] == before
}

func RuleHandKeepsTotal(b Branch, from, to, cents int) bool {
	if from < 0 || from >= len(b.Purses) || to < 0 || to >= len(b.Purses) || from == to {
		return true
	}
	total := b.Purses[from].Cents + b.Purses[to].Cents
	b.Hand(from, to, cents)
	return b.Purses[from].Cents+b.Purses[to].Cents == total
}
```

Two more say that a payment is counted once, and that paying out never leaves a purse below zero. A fifth is false on purpose, and `vergo try` finds an input that breaks it.

A rule about each element stays unproved if a loop calls a method on every element of a slice that the function made with `make`. It is proved if the loop writes the field itself.

## More proofs

Vergo already accepted the code of some rules that it could not prove. It now proves these too, without a new assumption. Lean checks each proof as before.

* **Structs in loops.** The search for facts about a loop looked at a struct as one value. It now treats each field as a loop variable, also in structs inside structs, and also the fields of a result. So it can guess that three counters add up to the index, or that a flag is set after the first pass. This proves rules about the highest bid, a tally with three counters, and code that reads from a `bytes.Reader`.
* **Numbers that grow.** For a loop such as `delay *= 2` that counts its passes, the search tries the limit `start * 2^i`, where `i` is the number of passes so far. If the rule limits the passes, the product cannot wrap around.
* **Number parsers.** `strconv.Atoi` has two loops with many ways through a pass. For a rule that checks the number afterwards, any result will do. So Vergo proves only that the call ends without a panic, and then the rule for every result that the call could have. If that fails, it goes on as before.
* **Numbers from bytes.** `int(b[0])<<8 | int(b[1])` is `int(b[0])*256 + int(b[1])`, because the second byte fits below the first.

[These rules](../../../testdata/rules/shop/auctions_test.go) are examples. A rule about a pause that triples with each try is false without a limit, and `vergo verify` shows a number of tries for which it wraps around.

`vergo try` and `vergo verify` also find more inputs that break a rule. Some tries now have parts that depend on each other: two structs that differ in one field, a sorted list, or two groups of texts that are equal once they are joined. Numbers and texts from the code that the rule reaches are used more often. This breaks a rule that says that two different pairs of a tenant and a name never have the same key `tenant + ":" + name`.

Some rules stay unproved:

* which number a text stands for, or which texts are numbers
* how large a number gets that a loop multiplies by another variable
* three or more bytes that are joined with `|` into a signed number

## Checks

The oracle compares 21 compiled Go functions with fresh and JSON-restored evaluation, then with executable and interpreted Lean, on linux/386 and linux/amd64. They cover indexes out of range, the same element twice, panics in the called method, loops, appends between calls, and index types other than `int`. One more test covers a nil outer pointer. The functions in the table above are rejected. Each target has a source challenge that the frozen contract rejects. Five rules are checked in a test of their own, two of them false.

With Lean 4.22.0 and Go 1.26.12 or 1.27.5 on PATH, run

```sh
go test -count=1 ./internal/core -run TestSliceElement
go test -count=1 ./cmd/vergo -run 'TestConformance/m103|TestSliceElementRules'
```
