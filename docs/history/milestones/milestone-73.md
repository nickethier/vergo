# Milestone 73 — Reading through pointers that may be nil
Historical, not current behavior.

[Go functions](../../../testdata/conformance/m73_config/probes.go) · [Contracts and proofs](../../../testdata/conformance/m73_config/verify/) · [Conformance suite](../../../testdata/conformance/m73_config/suite.yaml) · [Differential test](../../../internal/core/pointer_values_test.go)

Much Go code reads structs through pointers that may be nil, as in `c.GetLimit().GetMax()`. Vergo now models functions and [Go rules](../../rules.md) that do this, as long as they change no struct that a pointer can reach.

## What the proofs establish

* **Clamp** lowers a number to an optional limit behind two pointers. If either pointer is nil, it returns the number.
* **Within** is true exactly when both pointers are non-nil and the number is within the limit.
* **Strict** panics exactly when one of its two pointers is nil.
* **Default** returns the limit that the config points to, or a new one. Its result is never nil.
* **Counted** calls methods that check their receiver for nil and then change it.

The contracts cover linux/386 and linux/amd64.

## The model

A pointer to a struct becomes a Lean structure with two fields. `NonNil` says whether the pointer is non-nil, and `Value` is the struct that it points to. A pointer field inside that struct has the same form.

```lean
def Contract : Prop :=
  ∀ (c : GoRecords.«ConfigPointer») (n : Int),
    implementation c n = true ↔
      c.f_NonNil = true ∧ c.f_Value.f_Limit.f_NonNil = true ∧
        n ≤ c.f_Value.f_Limit.f_Value.f_Max
```

`Value` means nothing when `NonNil` is false, so a contract should say nothing about it there. Following a nil pointer is a panic in the model, as it is in Go.

## Why this is sound

Replacing a pointer by a copy of its struct is right only if nothing can tell the difference:

* **No writes.** The function and everything that it calls change no struct that a pointer can reach. A struct made in the function can be filled in before a pointer to it is kept, but not after.
* **No addresses.** Vergo rejects a comparison of two pointers, or of structs that contain pointers. A pointer can only be compared with nil.
* **No hidden nil.** Each read of `Value` must follow a test of `NonNil`, or a step that panics when it is false. The validator checks this again on the finished model, without using the first analysis.
* **No cycles.** A pointer field that leads back to its own struct type, as in a linked list, had no model here. [Milestone 109](milestone-109.md) adds one.

Vergo tries the older models first. They cover functions that change structs through pointers. The new model is used only when they reject the function, so existing contracts keep their form.

The caller must keep every struct that the function can reach unchanged during the call. Reports state this under `pointer_values`. The model also does not say whether two pointers are the same.

The older model of a method on a non-nil receiver changes in one way. A test of the receiver for nil is now allowed, and is false under the existing assumption that the receiver is not nil.

## Model boundary

These stay outside:

* a function that writes through one pointer and reads through another kind of pointer, or through a pointer field
* a pointer kept in a loop to a struct that the loop changes
* linked lists and trees (see [Milestone 109](milestone-109.md))
* pointers to slices; pointers to numbers and strings came with [Milestone 84](milestone-84.md)
* pointers held by an interface or a package variable

The [32-module benchmark](../../module-coverage.md) rises from 537 to 590 accepted functions of 5,476, and Lean accepts the models of all 53. The [rules benchmark](../../rule-coverage.md) gains three rules about pointers that may be nil, all proved, which makes 35 of 39.

`vergo try` now also makes nested pointers and slices of pointers, so it can find a nil that breaks a rule.

## Checks

The oracle compares 312 compiled Go observations per architecture with fresh and JSON-restored evaluation, then with executable and interpreted Lean. They include calls that panic on a nil pointer. Nineteen Go functions outside the model are rejected. One of them, `Stale`, runs natively to show that a store after the pointer was kept changes the result. Forged IR that skips a test for nil, swaps its branches or compares two pointers fails validation. Each target has a source challenge that the frozen contract rejects.

With Lean 4.22.0 and Go 1.26.12 or 1.27.5 on PATH, run

```sh
go test -count=1 ./internal/core -run 'TestPointerValue'
go test -count=1 ./cmd/vergo -run 'TestConformance/m73'
```
