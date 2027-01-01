# Milestone 69 — Methods that return their receiver
Historical, not current behavior.

[Go functions](../../../testdata/conformance/m69_chain/probes.go) · [Contracts and proofs](../../../testdata/conformance/m69_chain/verify/) · [Conformance suite](../../../testdata/conformance/m69_chain/suite.yaml) · [Differential test](../../../internal/core/receiver_results_test.go)

Many Go types have setters that return their receiver, so that calls can be chained, as in `New().Limit(5).Name("all")`. Vergo now models those methods, and the functions and [Go rules](../../rules.md) that chain them.

## What the proofs establish

* **Limit** changes the limit, or marks the query as bad when the number is negative. It returns the receiver on both paths.
* **Page** is a chain of two calls on its own receiver.
* **Build** returns the new struct at the start of a chain.
* **Alias** is a rule. After `r := q.Skip(n)`, a write through `r` changes `q`. It holds for every number.
* **Total** reads the struct at the end of a chain.

The contracts cover linux/386 and linux/amd64.

## Why this is sound

The returned pointer is a second name for a struct that the caller already has. Vergo first checks that every `return` in the method gives the receiver itself, or the result of another such method called on it. It then does two things:

* The model of the method has no separate result. It gives the final contents of the receiver, like the model of a method that returns nothing.
* In the caller, each use of the result becomes a use of the receiver, before any other check runs. So the rules for [a struct in a local variable](milestone-49.md) or for a receiver apply to both names together. For example, a function cannot return `q` and `q.Limit(n)` as two new structs.

Go does not order a field read against a call that changes the field in the same expression, as in `q.limit + q.Limit(n).limit`. Vergo still rejects that. In `q.Limit(n).limit` alone, the call gives the address to read from, so it comes first.

`vergo verify` and `vergo explain` say that the method returns its receiver. The compiled Go tests check that the two pointers are equal.

## Model boundary

These stay outside:

* a method that returns its receiver but changes nothing
* a method that can return nil or another struct, or that has another result beside the receiver
* a method that compares its receiver with nil

The [32-module benchmark](../../module-coverage.md) rises from 486 to 495 accepted functions of 5,476. All nine are setters, five in `levenshtein` and four in `mux`. The [rules benchmark](../../rule-coverage.md) has no rule with such a chain and stays at 27 of 30.

## Checks

The oracle compares 212 compiled Go observations per architecture with fresh and JSON-restored evaluation, then with executable and interpreted Lean. Thirteen Go functions that return or use the pointer in another way are rejected. Forged IR that declares this for a method without changes, or for a function, fails validation. Each target has a source challenge that the frozen contract rejects.

With Lean 4.22.0 and Go 1.26.12 or 1.27.5 on PATH, run

```sh
go test -count=1 ./internal/core -run 'TestReceiverResult'
go test -count=1 ./cmd/vergo -run 'TestConformance/m69'
```
