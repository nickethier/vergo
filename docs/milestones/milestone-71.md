# Milestone 71 — Floating-point values

[Go functions](../../testdata/conformance/m71_floats/probes.go) · [Contracts and proofs](../../testdata/conformance/m71_floats/verify/) · [Conformance suite](../../testdata/conformance/m71_floats/suite.yaml) · [Differential test](../../internal/core/floats_test.go) · [Lean definitions](../../internal/core/Float.lean)

Vergo rejected every function or rule with a `float32` or `float64` in it, even one that only compares two prices. It now models floating-point arguments, results, struct fields, read-only slices and constants. It models the six comparisons, a change of sign, and the functions in package `math` that need no more than these, such as `math.IsNaN`, `math.IsInf`, `math.Abs` and `math.Float64bits`. Arithmetic is not included.

## What the proofs establish

* **Clamp** returns a number in range when the limits are ordered. A NaN comes back with the same bits.
* **Finite** is true exactly when the bits below the sign are smaller than those of infinity.
* **Magnitude** (`math.Abs`) clears the sign bit and keeps every other bit, also for a NaN.
* **Grade** compares with the `float32` nearest to 0.1 and with the smallest one above zero. 0 and -0 are the same case.
* **Range.Raise** changes the limit only for a larger number, so never for a NaN.
* **Largest** returns an element that no other element exceeds, or the starting value. It skips NaNs.
* **Above** builds and returns a slice of the numbers above a limit, with their signs changed.
* **Rate** and **Step** read a map and an array that are package variables.

The contracts cover linux/386 and linux/amd64.

## Why this is sound

A floating-point value is modeled as the 32 or 64 bits that Go stores. Nothing is rounded, and 0 and -0 stay different values, as do two NaNs. The four functions that turn a number into its bits and back are therefore the identity.

The comparisons are defined on these bits with whole numbers, following IEEE 754. A NaN is not equal to, less than or greater than anything. The other values are ordered by sign and then by the remaining bits. The definitions are 20 lines of Lean. Lean's own `Float` is not used, because a proof cannot look into it. Nothing new has to be trusted.

A constant is rounded to the nearest value by the same Go library that the compiler uses, and the model shows the number beside its bits. As with other operations, Vergo writes each comparison in two forms, chosen by separate code, and Lean checks that they agree.

The Go specification does not say that a copy or a change of sign keeps the bits of a NaN. Compiled Go does on both architectures, and the differential test checks it.

## Rules

`vergo verify` proves [Go rules](../rules.md) about these values, including rules that call `math.IsNaN`. `vergo try` now also uses NaN, the infinities, -0 and the smallest number as inputs, and prints them as Go, for example `math.NaN()`.

## Model boundary

| Probe | Use |
|---|---|
| Fused | Arithmetic. `x*y + z` is rounded once on some processors and twice on others |
| Widen, Count | Conversions between `float32`, `float64` and integers |
| Smaller | `min` and `max`, which have rules of their own for NaN and -0 |
| Same | `==` on structs with floating-point fields |
| Lookup | Floating-point map keys |
| Boxed | A floating-point value in an interface |

Arrays of floating-point numbers, writes to a slice of them that is an argument, package maps with such keys, and `vergo conform` for these functions are also outside.

The [32-module benchmark](../module-coverage.md) rises from 529 to 537 accepted functions of 5,476. In the [rules benchmark](../rule-coverage.md), one new rule about a clamp is proved, and one that forgets NaN is shown to be false. A third needs arithmetic and stays blocked, as do 274 functions in the module benchmark, 15 of them for this reason alone.

## Checks

The oracle compares 800 compiled Go observations per architecture with fresh and JSON-restored evaluation, then with executable and interpreted Lean. They include every pair of 17 `float64` values: both zeros, the smallest and largest numbers, both infinities, and signaling and quiet NaNs. Six changes to the Lean definitions or to one of the two forms are rejected, and so is IR that adds two floating-point numbers, mixes widths or treats bits as a number without a cast. Each target has a source challenge that the frozen contract rejects.

With Lean 4.22.0 and Go 1.26.12 or 1.27.5 on PATH, run

```sh
go test -count=1 ./internal/core -run 'TestFloat'
go test -count=1 ./cmd/vergo -run 'TestConformance/m71'
```
