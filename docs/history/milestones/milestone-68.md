# Milestone 68 — Variadic parameters
Historical, not current behavior.

[Go functions](../../../testdata/conformance/m68_variadic/probes.go) · [Rejected functions](../../../testdata/conformance/m68_variadic/rejected.go) · [Contracts and proofs](../../../testdata/conformance/m68_variadic/verify/) · [Conformance suite](../../../testdata/conformance/m68_variadic/suite.yaml) · [Differential test](../../../internal/core/variadic_test.go)

Go functions take optional values with a parameter such as `size ...int`, and helpers such as `FirstSet(flag, env, "main")` take any number of values. Vergo rejected every function with such a parameter. Now it accepts them, and calls to them.

## What the proofs establish

* **Spread** passes a slice with `ns...`. The first element is the size, and an empty slice gives the default 16.
* **Total** adds three extra arguments in a loop. The loop ends at its fourth visit, and the sum wraps around at the size of an `int`.
* **Name** returns the first of a flag, a setting and a default that is not empty.
* **Within** checks a number against two limits, which are structs.
* **Tail** returns its extra arguments in order.

The contracts cover linux/386 and linux/amd64.

## The model

Inside the function, the parameter is a slice, so it has the model and the limits of any other slice parameter. The function reads it. If it could write to the slice, a caller that passed one with `ns...` would see the change.

Go turns the extra arguments of a call into a hidden array and passes a slice of it. The model passes the list of the arguments, as for a [slice literal](milestone-63.md). Without extra arguments, the slice is nil and the list is empty.

The IR records that the function is variadic only so that `vergo conform` can write a valid Go call. The model does not depend on it.

## Proofs of Go rules

A rule often calls such a function with a few arguments, as in `Sum(n, 1, 2) == n+3`. The number of passes of the loop is then known, so the proof follows them one by one, as it does for [package variables](milestone-64.md). The [test](../../../cmd/vergo/prove_test.go) proves seven rules and finds two false ones.

`vergo scan` also suggests rules about variadic functions now.

## Remaining rejections

| Probe | Why |
|---|---|
| Build | Functional options are functions. Since [milestone 94](milestone-94.md), a caller that names its options works |
| Count, Mixed | `...any` takes interfaces. Since [milestone 93](milestone-93.md), both work |
| Text | It calls `fmt.Sprint` |
| Lists | Slices of slices |
| Clear | A write that the caller could see |

A rule itself cannot be variadic. It can take a slice and pass it with `...`.

## Effect on the benchmarks

On the [32-module benchmark](../../module-coverage.md), accepted functions rise by 3 of 5,476. Most variadic functions there take functional options, `...any` or slices that they keep.

The [rules benchmark](../../rule-coverage.md) gains three rules, about a default value and an optional size. Vergo proves all three.

## Checks

The oracle compares 88 compiled Go observations per architecture with fresh and JSON-restored evaluation, then with executable and interpreted Lean. They include calls without extra arguments, nil and empty slices, sums that wrap, and one unit of fuel less than a loop needs. Each target has a source challenge that the frozen contract rejects.

With Lean 4.22.0 and Go 1.26.12 or 1.27.5 on PATH, run

```sh
go test -count=1 ./internal/core -run 'TestVariadic'
go test -count=1 ./cmd/vergo -run 'TestConformance/m68|TestVerifyVariadicRules'
```
