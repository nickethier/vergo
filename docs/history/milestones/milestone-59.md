# Milestone 59 — Constructors that can fail
Historical, not current behavior.

[Go functions](../../../testdata/conformance/m59_open/probes.go) · [Contracts and proofs](../../../testdata/conformance/m59_open/verify/) · [Conformance suite](../../../testdata/conformance/m59_open/suite.yaml) · [Differential test](../../../internal/core/nil_results_test.go)

[Milestone 57](milestone-57.md) let a function return a pointer to a struct that it made, but not nil. Many constructors return nil with an error, as in `func Open(balance int64) (*Account, error)`. Now Vergo models those too, and the functions and [Go rules](../../rules.md) that call them.

## What the proofs establish

* **Open** returns an account and no error for a balance from 0 to 1000, and an error for every other balance.
* **Spend** is a rule about an account that `Open` made. It holds for every balance and amount.
* **Must** panics exactly where `Open` returns an error.
* **Pay** opens two accounts. When the second fails, the first keeps its balance.

The contracts cover linux/386 and linux/amd64.

## Why this is sound

The model returns the contents of a struct, not a pointer. For a nil there are no contents, so the model returns a zero struct. That would be wrong if a caller followed the pointer, because Go panics there. Two checks prevent it.

* In the constructor, each `return` of a nil has an error that cannot be nil on that path: a new error, a package variable that holds one, or an error that the path has compared with nil.
* In a caller, each use of the pointer is on a path that has compared the error from the same call with nil, and found it nil. A use can be a read or write of a field, a copy of the struct or a method call.

A function can also return the pointer without a use, as long as it returns the error of the same call beside it or has checked that error.

Both checks run twice. The compiler makes them on the Go code. The validator makes them again on the IR, from the conditions of the branches on each path.

`vergo verify` and `vergo explain` state what a contract can and cannot say about such a result. A contract cannot tell nil from a pointer to a zero struct, so it should describe the struct only when there is no error. `vergo conform` compares a nil beside an error with a zero struct.

## Model boundary

These stay outside:

* a function that can return nil without an error, or that has no error result
* an error that is not the last result
* a comparison of the pointer with nil, as in `a == nil`
* the other limits of [Milestone 57](milestone-57.md), such as loops, fields that Vergo cannot model and functions that return their receiver

The [rules benchmark](../../rule-coverage.md) rises from 21 to 22 settled rules of 24. The [32-module benchmark](../../module-coverage.md) stays at 445 accepted functions of 5,476: of the 66 functions there that return one pointer and an error, 62 also call code in other modules or the standard library that Vergo cannot translate, and 52 use slices in a way that it does not support. So this change helps rules about your own code first.

## Checks

The oracle compares 336 compiled Go observations per architecture with fresh and JSON-restored evaluation, then with executable and interpreted Lean. Forged IR that returns nil without an error, turns a comparison round, drops it or uses the pointer before it fails validation. Fifteen Go functions that use the pointer or return nil without a check are rejected. Each target has a source challenge that the frozen contract rejects.

With Lean 4.22.0 and Go 1.26.12 or 1.27.5 on PATH, run

```sh
go test -count=1 ./internal/core -run 'TestNilResult'
go test -count=1 ./cmd/vergo -run 'TestConformance/m59'
```
