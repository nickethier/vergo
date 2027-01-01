# Milestone 54 — Pointer inputs with methods
Historical, not current behavior.

[Go functions](../../../testdata/conformance/m54_pointers/probes.go) · [Contracts and proofs](../../../testdata/conformance/m54_pointers/verify/) · [Conformance suite](../../../testdata/conformance/m54_pointers/suite.yaml) · [Differential test](../../../internal/core/pointer_calls_test.go)

A function could take pointers and read or write their fields ([Milestone 16](milestone-16.md), [Milestone 36](milestone-36.md)), but it could not call the methods of the struct behind them. A [Go rule](../../rules.md) with a pointer input was never proved, not even one that called no method. Now a function can call those methods wherever the pointer is not nil, and `vergo verify` and `vergo try` accept rules that take pointers.

## What the proofs establish

* **Checked** is a rule that takes a pointer. It holds for nil and for every account and amount.
* **Move** takes from one account and puts into another. With one account behind both pointers, the balance ends where it started.
* **Hand** changes the owner of one account. The second pointer sees the change exactly when it is the same account.

The contracts cover linux/386 and linux/amd64.

## Why this is sound

The model already splits a function into one case for each way that its pointers can be nil or equal. Inside a case, every pointer is nil or names one known struct. A method call therefore passes the current contents of that struct, and a method that writes gives back the next contents. Two equal pointers name one struct, so a call through one is visible through the other.

* A call where the pointer is nil in some case is rejected. The method would decide what happens there, and its own model assumes a receiver that is not nil.
* A method that writes must not be able to panic, because the panic would hide what it had written. A method that only reads may panic, and the outcome then holds the contents from before the call.
* Go does not order a field read against a call in the same statement. With two pointers, the read and the call can meet in one struct, so Vergo rejects the statement unless the two are known to be different structs.

Every store and call is logged. The validator replays the log in each case. It rejects a method that gets anything but the current contents, a call through a pointer that is nil or a copy of an earlier one, and a final snapshot that lost a write.

## Rules with pointers

A rule is proved when its own result is true for every input. What the pointers hold afterwards is not part of the claim. `vergo try` now makes pointers to structs. It tries nil and two pointers to the same struct, and prints the latter as `b=a`. `-save` gives such a struct a variable, so the saved test passes the same pointer twice.

The struct can have string fields, and the function can take strings and pass a copy of the struct to ordinary functions.

## Model boundary

These stay outside:

* a struct with a slice, an array or a field that Vergo cannot model
* pointers to two different struct types in one function
* a function with a loop, or a call of a method with a loop
* a method that takes another pointer, as in `a.Merge(b)`, and a method of a nested struct, as in `a.limits.Width()`
* a function that also calls a plain function which changes the struct
* division in the function itself
* a method that returns a slice or array, and a plain function that takes a copy of the struct and can panic

The [rules benchmark](../../rule-coverage.md) rises from 18 to 19 settled rules of 21. The [32-module benchmark](../../module-coverage.md) stays at 395 accepted functions of 5,476.

## Checks

The oracle compares 444 compiled Go observations per architecture with fresh and JSON-restored evaluation, then with executable and interpreted Lean. They include nil pointers, shared structs and a panic after a write. Forged IR that drops a write, uses old contents or calls through the wrong pointer fails validation. Each target has a source challenge that the frozen contract rejects. Tests also check that Lean does not prove a rule that is false only for nil or only for two equal pointers.

With Lean 4.22.0 and Go 1.26.12 or 1.27.5 on PATH, run

```sh
go test -count=1 ./internal/core -run 'TestPointerCall'
go test -count=1 ./cmd/vergo -run 'TestConformance/m54|TestVerifyPointerRules'
```
