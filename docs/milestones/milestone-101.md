# Milestone 101 — Generic types and functions

[Go functions](../../testdata/conformance/m101_generics/probes.go) · [Rejected functions](../../testdata/conformance/m101_generics/rejected.go) · [Contracts and proofs](../../testdata/conformance/m101_generics/verify/) · [Conformance suite](../../testdata/conformance/m101_generics/suite.yaml) · [Copies](../../internal/core/generic_copies.go) · [Differential test](../../internal/core/generic_copies_test.go)

Ordinary Go code uses generics through small types and the standard library:

```go
type Set[T comparable] struct{ m map[T]struct{} }

func (s Set[T]) Has(v T) bool { _, ok := s.m[v]; return ok }

func (b Badge) HasRole(role string) bool { return slices.Contains(b.Roles, role) }
```

Vergo had models of generic functions for a few shapes, mostly with numbers. It rejected every method of a generic type, and `slices.Contains` for strings. It now follows both.

## What the proofs establish

* **Named** is true exactly when both names are keys of the set's map.
* **Set[string].Has** and **Option[string].OrElse** are methods of a generic type, selected with their type arguments.
* **Popped** uses a stack of strings and a stack of numbers in one function. The last text pushed comes back first, and a longer text empties the stack.
* **Between** calls a function on any ordered type with a named string type. The result is never below the lower text or above the higher one, and a text between them stays.

The contracts cover linux/386 and linux/amd64.

## The model

Vergo already copies functions that take [functions as values](milestone-94.md). A copy now also replaces each type parameter by its type argument. For `slices.Contains(b.Roles, role)` it is the ordinary function

```go
func Contains(s []string, v string) bool { return Index(s, v) >= 0 }
```

and `Index` gets a copy of its own. A method of `Set[string]` is copied in the same way, with `Set[string]` as its receiver. Each set of type arguments has its own copy and its own struct in Lean.

Two things in the standard library need more than new types:

* `slices.Clone` tells a nil slice from an empty one, which a model of a slice does not. The copy always appends to a new slice. The difference between nil and empty cannot be seen in the model, and code that compares a slice with nil has no model.
* `min` and `max` of strings become a comparison in a function of their own.

## Why this is sound

* The copy is Go code that Go's own type checker accepts, so a wrong replacement of a type is an error, not a wrong model. All checks for panics, shared memory and writes apply to it.
* A field of a generic type is looked up again in the type with its arguments, not carried over from the generic declaration.
* Type arguments must satisfy the constraints. An explicit list for a function that is not generic, or with the wrong length, is an error.
* A type declared inside a generic function is a different type for each set of arguments. Such functions are rejected.
* Vergo uses the copies only for a function that no other model accepts, so no earlier model changes.

A proof covers the type arguments of its model and no others. For a generic function by itself, scan picks arguments that the constraints allow, such as `uint64`, and shows them.

## Model boundary

| Probe | Use |
|---|---|
| Bare, Absent | Comparing a slice with nil |
| Concat | `slices.Concat` for strings |
| Turned | `slices.Reverse` on a slice of strings |
| Declared, wrap | A type declared inside a generic function |
| Tree.Depth | A generic type that refers to itself |
| Keep | A generic function by itself that takes a function. A call such as the one in Kept is accepted. |

The packages `sync`, `sync/atomic`, `unique` and `iter` are not copied.

## Rules in Go

The [rules benchmark](../rule-coverage.md) gains fourteen rules about badges, a blocked list, optional settings and an undo history. Thirteen are proved. `vergo try` breaks the last one, which is false on purpose, and prints generic types with their arguments, as in `History[Badge]{}`.

## Checks

The oracle compares compiled Go calls of thirteen functions on eight texts per architecture with fresh and JSON-restored evaluation, then with executable and interpreted Lean. The texts include an empty one, one that is not UTF-8 and lengths that move each search result. Each target has a source challenge that the frozen contract rejects.

With Lean 4.22.0 and Go 1.26.12 or 1.27.5 on PATH, run

```sh
go test -count=1 ./internal/core -run 'TestGeneric'
go test -count=1 ./cmd/vergo -run 'TestConformance/m101|TestGenericRules'
```
