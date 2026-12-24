# Milestone 70 — Call several functions with loops

[Go functions](../../testdata/conformance/m70_versions/probes.go) · [Rejected functions](../../testdata/conformance/m70_versions/rejected.go) · [Contracts and proofs](../../testdata/conformance/m70_versions/verify/) · [Conformance suite](../../testdata/conformance/m70_versions/suite.yaml) · [Rendering](../../internal/core/own_fuel.go) · [Lean definitions](../../internal/core/Fuel.lean) · [Differential test](../../internal/core/own_fuel_test.go)

A parser usually calls the same small loop several times: read a number, skip a dot, read the next number. Vergo accepted one call to a function with a loop, and rejected most functions that made two. It now accepts any number of such calls, before a loop, inside one, on some branches only, and through several levels of functions. This also covers `strings.LastIndex` with one fixed byte, whose Go source searches in a loop.

## What the proofs establish

* **Release** reads a version such as `1.27` by calling the same loop twice. When it reports success, the string is two numbers with a dot between them.
* **Letters** calls a loop before its own loop and on every pass. The count is at most the length of the string, and it is zero only for a string of spaces.

Both contracts also say how much fuel is enough, for strings shorter than 2^31 bytes. They cover linux/386 and linux/amd64.

## How it works

The model of a loop takes `fuel`, one unit for each visit of the loop header. A caller of several loops takes `fuel` too, and **every call starts with all of it**. A call that runs out makes the caller run out, and a call that panics makes the caller panic. So fuel for the longest single loop is enough, and a proof can use a lemma about each callee with the same `fuel` in every call.

In Lean, `Vergo.Run` describes how a call ended, and `Vergo.Run.bind` continues with its result. The steps of a loop that makes such calls get the original amount as another argument, `budget`.

A function that Vergo already accepted keeps its old model, where one call shares its fuel with the caller. The 64 frozen models did not change. The IR has a new field, `own_fuel`, and the wire version is the same.

## Remaining rejections

| Probe | Use |
|---|---|
| Fills | Calls to a loop that writes a slice |
| Added | A method that writes its receiver and calls several loops |

The caller and the functions it calls must return numbers, Booleans, strings, errors or structs of these. They can read any number of slices, such as `Same(a, b)`, because none of these functions can write one. The caller can be a method that only reads its receiver. The theorem `implementation_stable`, which says that more fuel gives the same result, is generated only for functions that do not make such calls.

`vergo verify` has no automatic proof yet for a [Go rule](../rules.md) that needs the results of several loops. Such a rule is `unproved` instead of `blocked`, and `vergo try` tests it.

## Effect on the benchmarks

On the [32-module benchmark](../module-coverage.md), accepted functions rise from 495 to 529 of 5,476 with [milestone 62](milestone-62.md), which came in the same change. They include all of golang.org/x/mod/semver except its sorting. Lean confirmed that the generated model agrees with the extracted code for all 34, on both platforms. In the [rules benchmark](../rule-coverage.md), a rule about a helper that compares two slices is now proved.

## Checks

The oracle compares 301 compiled Go observations per architecture with fresh and JSON-restored evaluation, then with executable and interpreted Lean. Each function also runs with one unit of fuel too few. Each target has a source challenge that the frozen contract rejects.

With Lean 4.22.0 and Go 1.26.12 or 1.27.5 on PATH, run

```sh
go test -count=1 ./internal/core -run 'TestOwnFuel'
go test -count=1 ./cmd/vergo -run 'TestConformance/m70'
```
