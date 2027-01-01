# Milestone 93 — Interface values and type switches
Historical, not current behavior.

[Go functions](../../../testdata/conformance/m93_interfaces/probes.go) · [Contracts and proofs](../../../testdata/conformance/m93_interfaces/verify/) · [Conformance suite](../../../testdata/conformance/m93_interfaces/suite.yaml) · [Differential test](../../../internal/core/variants_test.go)

Much Go code takes an `any` and switches on its type, or keeps one of several structs in an interface field, as protobuf does for a `oneof`. Vergo now models such functions and [Go rules](../../rules.md) about them. An interface can be a parameter, a result, a struct field or the element of a slice.

## What the proofs establish

* **Or** returns the number in an `any`, or another number for nil and for every other type.
* **Must** panics exactly when its argument does not hold an `int64`.
* **Message.GetText** returns the text of a message that holds one. It panics only on a nil `*Text` inside the interface.
* **Cost** returns the number that it finds in a type switch, and -1 for a type that it does not mention.
* **Classes** passes values of three types to a function that tells them apart.

The contracts cover linux/386 and linux/amd64.

## The model

An interface becomes a Lean structure with a field `Kind` and a field for each type that the code looks for in it or puts into it:

```lean
structure GoRecords.«Body» where
  «f_Kind» : BitVec 8
  «f_TextPointer» : GoRecords.«TextPointer»
  «f_NumberPointer» : GoRecords.«NumberPointer»
  «f_Empty» : GoRecords.«Empty»
```

`Kind` is 0 for a nil interface and n for a value of the nth type, which is then in the field of that type. The other fields mean nothing. Any other `Kind` stands for a value of some type that the code does not mention.

```lean
def Contract : Prop :=
  ∀ (v : GoRecords.«Any»),
    implementation v = if v.f_Kind = 1 then .done v.f_Int64 else .panic
```

The types come from the whole call graph of the function, so all of its functions share one structure for each interface.

## Why this is sound

A caller can pass a type that Vergo has never seen. The model does not assume otherwise: such a value has a `Kind` that no case matches, just as in Go. So it does not matter whether an interface is sealed, and no new assumption is needed.

* **Fields that mean nothing.** Validation accepts a read of a type's field only on a path that has found the `Kind` for it.
* **Nil pointers.** An interface that holds a nil `*Text` is not nil. Its `Kind` says `*Text`, and the pointer in the field is nil.
* **Later changes.** The model holds the value from the moment when it went into the interface. Vergo rejects a function that can change what the value points to, or the elements of a slice, afterwards.
* **Method calls.** Vergo follows one only where the path knows the type. A type that the code does not mention could do anything in its method.

Vergo uses this model only when no older one describes the function.

## Model boundary

| Probe | Use |
|---|---|
| Open | A method call on a value that can have any type |
| Stringer | A type assertion to another interface |
| Widen | A conversion to another interface when the type is not known |
| Equal | A comparison of two interfaces, which can panic |
| Recursive | A read of an interface inside a value of the same interface |
| StaleMap | A map inside an interface |
| Stale, StaleCall, StaleList, StaleAppend, Write | A change to a value that an interface holds |

A type without a model can be in the list. The model then knows that the interface holds it, and rejects only code that uses the value.

## Effect on the benchmarks

The [32-module benchmark](../../module-coverage.md) rises from 930 to 1007 accepted functions of 5,476. Before, 104 functions had interfaces as their only blocker. Now 19 have.

The [rules benchmark](../../rule-coverage.md) gains ten rules about interfaces. Nine are proved, and `vergo try` finds an input that breaks the tenth, which is false on purpose. That makes 111 of 122.

`vergo try` now makes interface values. It uses the types that the code looks for, the types of the package that implement the interface, and a few basic types for `any`.

## Checks

The oracle compares 197 compiled Go calls per architecture with fresh and JSON-restored evaluation, then with executable and interpreted Lean. The fields that mean nothing get junk there, so a model that reads one gives a wrong result. Eleven Go functions outside the model are rejected. Forged IR that skips a test of `Kind`, tests another one or swaps the sides fails validation. Each target has a source challenge that the frozen contract rejects.

With Lean 4.22.0 and Go 1.26.12 or 1.27.5 on PATH, run

```sh
go test -count=1 ./internal/core -run 'TestOpenInterface'
go test -count=1 ./cmd/vergo -run 'TestConformance/m93|TestInterfaceRules'
```
