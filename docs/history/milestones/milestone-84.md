# Milestone 84 — Optional numbers and strings
Historical, not current behavior.

[Go functions](../../../testdata/conformance/m84_optional/probes.go) · [Contracts and proofs](../../../testdata/conformance/m84_optional/verify/) · [Conformance suite](../../../testdata/conformance/m84_optional/suite.yaml) · [Differential test](../../../internal/core/optional_values_test.go)

Go code often uses a pointer to say that a value may be missing, such as `Retries *int64` in a settings struct. Vergo now models functions and [Go rules](../../rules.md) that read numbers, Booleans and strings through such pointers.

## What the proofs establish

* **Clamp** keeps a number between two bounds, each of which can be nil.
* **Merge** replaces exactly the fields that the second settings struct sets.
* **Settings.GetRetries** returns the default for nil settings and for settings without a number. It calls a generic helper.
* **Must** panics exactly when its pointer is nil.
* **Filled** returns a struct with new pointers to its arguments and to a local variable.

The contracts cover linux/386 and linux/amd64.

## The model

The model is the one of [Milestone 73](milestone-73.md). A pointer becomes a Lean structure with the fields `NonNil` and `Value`, and `Value` means nothing when `NonNil` is false:

```lean
def Contract : Prop :=
  ∀ (p : GoRecords.«Int64Pointer»),
    implementation p = if p.f_NonNil then .done p.f_Value else .panic
```

Named types share the structure of the number that they stand for, as in the rest of the model. A `*time.Duration` is an `Int64Pointer`.

## Why this is sound

The four reasons in Milestone 73 hold for any value. Nothing that a pointer can reach changes during the call, pointers are compared only with nil, and each read of `Value` follows a test or a step that panics.

Taking the address of a variable is the new case. In `func Of(n int64) *int64 { return &n }` the model holds the value of `n` at that moment. This is right only if nothing changes `n` later. Vergo therefore rejects a store that can run after the address was kept, in the same way as for structs. `Doubled` changes its variable before it returns the address, and has a model. `Stale` changes it afterwards, and has none.

## Model boundary

| Probe | Use |
|---|---|
| Set, Swap | A write through a pointer |
| Same | A comparison of two pointers |
| Stale, StaleField | A change after the address was kept |
| Save | A pointer kept in a package variable |
| Row, Twice | A pointer to an array or to another pointer |

[Milestone 85](milestone-85.md) added the address of a slice element, and loops that keep a pointer.

## Effect on the benchmarks

The [32-module benchmark](../../module-coverage.md) rises from 819 to 858 accepted functions of 5,476, and Lean accepts the models of all 39. Only a few of them use a pointer to a number. Most of the others came with two smaller gaps that this work closed. A method on a slice of pointers, such as `Less` for sorting, has a model even if the structs have fields without one. A generic function can return the zero value of its type parameter.

The [rules benchmark](../../rule-coverage.md) gains three rules about optional values, all proved. That makes 69 of 76.

`vergo try` now makes pointers to numbers, Booleans and strings. It prints them as `&[]int{5}[0]`, which is valid in every version of Go.

## Checks

The oracle compares 311 compiled Go calls per architecture with fresh and JSON-restored evaluation, then with executable and interpreted Lean. Eight Go functions outside the model are rejected. `Stale` and `StaleField` also run natively, to show that the later store changes the result. Forged IR that skips a test for nil, or tests another pointer, fails validation. Each target has a source challenge that the frozen contract rejects.

With Lean 4.22.0 and Go 1.26.12 or 1.27.5 on PATH, run

```sh
go test -count=1 ./internal/core -run 'TestOptionalValue'
go test -count=1 ./cmd/vergo -run 'TestConformance/m84'
```
