# Milestone 62 — Loops that call functions which can panic
Historical, not current behavior.

[Go functions](../../../testdata/conformance/m62_steps/probes.go) · [Rejected functions](../../../testdata/conformance/m62_steps/rejected.go) · [Contracts and proofs](../../../testdata/conformance/m62_steps/verify/) · [Conformance suite](../../../testdata/conformance/m62_steps/suite.yaml) · [Rendering](../../../internal/core/panic_render.go) · [Differential test](../../../internal/core/steps_test.go)

A function that indexes a string, slices one or divides can panic. Vergo rejected a loop that called such a function, even when the call was safe. It also needed every function called in a loop to return one number or Boolean. A loop can now call functions that panic, and functions that take or return strings, structs, errors or several results, such as `strings.Cut`.

## What the proofs establish

* **Divisions** divides a number in a helper until it is zero. A divisor of zero panics in the first call, and any divisor above one ends the loop.
* **LastField** calls `strings.Cut` in a loop. The result is the end of the string, has no comma, and starts after the last one. The contract covers strings shorter than 2^31 bytes and relies on the [assumption about byte searches](milestone-60.md).

The contracts cover linux/386 and linux/amd64.

## How it works

The model of the helper returns either a result or a panic. In the loop, a result continues the visit and a panic ends the loop with a panic. Calls happen in the order that Go makes them, so a visit that panics early never sees later results.

No IR operation or wire version was added. The 64 frozen models did not change.

## Remaining rejections

| Probe | Use |
|---|---|
| Fill | A loop that calls a function which writes a slice |

[Milestone 70](milestone-70.md) added calls to functions that have a loop themselves.

In a loop, a method that writes its receiver still cannot call a function that can panic. Neither can a function that writes a slice. A loop still cannot keep a struct from one visit to the next, only its fields.

## Effect on the benchmarks

On the [32-module benchmark](../../module-coverage.md), accepted functions rise from 495 to 529 of 5,476 with [milestone 70](milestone-70.md), which came in the same change. Lean confirmed that the generated model agrees with the extracted code for all 34, on both platforms.

## Checks

The oracle compares 268 compiled Go observations per architecture with fresh and JSON-restored evaluation, then with executable and interpreted Lean. Each loop also runs with one unit of fuel too few. Each target has a source challenge that the frozen contract rejects.

With Lean 4.22.0 and Go 1.26.12 or 1.27.5 on PATH, run

```sh
go test -count=1 ./internal/core -run 'TestSteps'
go test -count=1 ./cmd/vergo -run 'TestConformance/m62'
```
