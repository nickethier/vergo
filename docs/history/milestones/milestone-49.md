# Milestone 49 — Pointer methods on local structs
Historical, not current behavior.

[Go functions](../../../testdata/conformance/m49_locals/probes.go) · [Contracts and proofs](../../../testdata/conformance/m49_locals/verify/) · [Conformance suite](../../../testdata/conformance/m49_locals/suite.yaml) · [Differential test](../../../internal/core/local_structs_test.go)

Before this milestone, a function could not build a struct and call a pointer method on it. That is the natural way to write a [Go rule](../../rules.md) about a method that changes its receiver, and it blocked seven of the 21 rules in the [rules benchmark](../../rule-coverage.md). A function can now do this with a struct in its own variable, including a struct that it receives by value.

## What the proofs establish

* **Spend** builds an account and takes from it twice. The second call starts from what the first one left.
* **Move** takes an amount from one struct and adds it to another. Each struct keeps its own changes.
* **Slot** changes a struct through two names for the same address. All three writes count, and an index outside the array panics.
* **Ordered** is a rule with `||` and `&&`. It holds for every balance and amount.

The contracts cover linux/386 and linux/amd64.

## Why this is sound

A local struct is modeled as a value. Each write and each call of a writing method replaces the value. That is correct while nothing else can reach the struct, so Vergo checks every use of its address:

| Use of the address | Decision |
|---|---|
| Read or write a field, or copy the whole struct | Accept |
| Call a pointer method of the struct | Accept, and check that method as in [Milestone 48](milestone-48.md#why-this-is-sound) |
| Give it a second name, as in `b := &a` | Accept. Both names mean the same value. |
| Pass it, or the address of a field, to any other function | Reject. Since [milestone 124](milestone-124.md), Vergo follows a call of a function whose code it has |
| Return it, store it, capture it, compare it or convert it to an interface | Reject |
| Choose between two addresses, or use it in `defer` or `go` | Reject |

The report therefore lists no assumption about a non-nil receiver or exclusive access for such a function. Both facts are checked.

The value that a function receives is a copy, so its arrays are new memory. A slice field may still share memory with the caller, and Vergo already forbids writes through a slice.

Go leaves the order open when one expression reads a field and also calls a method that changes it. Vergo rejects such a statement here too, with the same check as for a receiver. `Unordered` is an example. `Ordered` reads fields next to calls where `&&` and `||` fix the order.

The extracted program records every write and call for each local struct. The validator replays them in order from the zero value. It rejects a call that gets an old state or the state of another struct, and a change that is dropped.

## A fix for calls with several arguments

Lean could not check the generated agreement proof when a function branched on a `bool` that came with other results from a call with three or more arguments. `vergo verify` reported an error in Vergo itself. A pointer method with two arguments that returns a `bool` has this shape, but plain functions had the problem before this milestone too. The generated code now states the type of the results. `Account.Pay` and `Settle` cover it.

## Model boundary

These stay outside:

* a struct with a field that Vergo cannot model
* a loop in the function that owns the struct, or in a method that it calls
* a method that takes a pointer to a second struct, as in `a.Merge(&b)`
* a pointer that a function receives, unless it is the receiver
* a function that also uses a local map (lifted by [Milestone 79](milestone-79.md))

The rules benchmark rises from 6 to 9 settled rules of 21. On the [32-module benchmark](../../module-coverage.md), accepted functions rise from 369 to 371 of 5,476. Lean accepts the generated agreement proof for both.

## Checks

The oracle compares 312 compiled Go observations per architecture with fresh and JSON-restored evaluation, then with executable and interpreted Lean. Forged IR that calls a method on an old state, confuses two structs, or drops a write or a call fails validation. Twelve functions that use the address in another way are rejected. Each target has a source challenge that the frozen contract rejects.

With Lean 4.22.0 and Go 1.26.12 or 1.27.5 on PATH, run

```sh
go test -count=1 ./internal/core -run 'TestLocalStruct'
go test -count=1 ./cmd/vergo -run 'TestConformance/m49'
```
