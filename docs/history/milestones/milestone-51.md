# Milestone 51 — Skipped fields in functions and rules
Historical, not current behavior.

[Go functions](../../../testdata/conformance/m51_partial/probes.go) · [Contracts and proofs](../../../testdata/conformance/m51_partial/verify/) · [Conformance suite](../../../testdata/conformance/m51_partial/suite.yaml) · [Differential test](../../../internal/core/partial_structs_test.go)

[Milestone 46](milestone-46.md) let a method have a receiver with fields that Vergo cannot model, such as a map or a callback. A function could not take or build such a struct, so a [Go rule](../../rules.md) could not check its methods. Now it can, as long as no reachable code uses those fields.

## What the proofs establish

* **Keeps** is a rule about a limiter that also holds a map, a callback and a pointer. The rule holds for every limit, use and amount.
* **Twice** takes such a struct by value and changes its own copy twice.
* **Share** takes a struct that contains two limiters and copies each one out.

The contracts cover linux/386 and linux/amd64.

## Why this is sound

The argument of Milestone 46 does not depend on the receiver. If no reachable code can observe a field, two structs that differ only in that field give the same results. Vergo now applies the same checks to every struct type that a function takes by value or keeps in a variable, and to the structs nested in them. Reading, writing, comparing, converting, returning or storing the field is rejected, in the function and in everything it calls.

The struct type alone decides which fields are skipped, so a function and the methods it calls share one structure. The validator checks this again. It also rejects a result that contains a struct with skipped fields, because a contract could mistake it for a complete one.

The report lists the skipped fields of each struct that goes into or out of a function. A struct that never leaves the function has no value that a contract could mention, so it is not listed.

## Trying such a rule

`vergo try` cannot make a map or a pointer. It now leaves such a field at its zero value and prints which fields it left out. Before, it skipped the whole rule. A failing input that it finds is still a real one, because the zero value is valid Go.

## Model boundary

These stay outside:

* a function that returns such a struct, including a constructor that a rule calls ([Milestone 61](milestone-61.md) lifts this for pointers to new structs, and [Milestone 102](milestone-102.md) for all)
* setting a skipped field in a struct literal, as in `Limiter{max: 5, names: map[string]uint64{}}` (lifted by Milestone 61)
* a method that takes a second struct type with skipped fields, as in `Limiter.Room` (lifted by Milestone 102)
* a local struct with skipped fields inside a function that the rule calls, unless the rule also uses that type

The [rules benchmark](../../rule-coverage.md) rises from 11 to 14 settled rules of 21. One of the three is about `time.Time`, whose time zone pointer is now skipped. `Before`, `After` and `Equal` never read it. On the [32-module benchmark](../../module-coverage.md), accepted functions rise from 390 to 392 of 5,476. Lean accepts the generated agreement proof for both.

## Checks

The oracle compares 144 compiled Go observations per architecture with fresh and JSON-restored evaluation, then with executable and interpreted Lean. The Go side runs each input with empty and with filled skipped fields and requires the same result. Forged IR that returns or compares such a struct, or whose callee forgets the skipped fields, fails validation. Thirteen functions that use a skipped field are rejected. Each target has a source challenge that the frozen contract rejects.

With Lean 4.22.0 and Go 1.26.12 or 1.27.5 on PATH, run

```sh
go test -count=1 ./internal/core -run 'TestPartialStruct'
go test -count=1 ./cmd/vergo -run 'TestConformance/m51'
```
