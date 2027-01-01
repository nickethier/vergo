# Milestone 58 — Strings in loops
Historical, not current behavior.

[Go functions](../../../testdata/conformance/m58_scanning/probes.go) · [Rejected functions](../../../testdata/conformance/m58_scanning/rejected.go) · [Contracts and proofs](../../../testdata/conformance/m58_scanning/verify/) · [Conformance suite](../../../testdata/conformance/m58_scanning/suite.yaml) · [Loop state](../../../internal/core/loop_plan.go) · [Differential test](../../../internal/core/scanning_test.go)

Small parsers walk through a string and return pieces of it. Vergo accepted a loop that reads one string, but not one that slices it, returns a piece, keeps the rest for the next visit or takes a second string. It now accepts all of these, in your own packages and in the packages you call.

## What the proofs establish

* **Trim** drops leading spaces with `s = s[1:]`. The result is the string without its leading spaces, and one visit per byte plus one is enough.
* **Cut** splits a string before its first comma. The two parts make up the whole string, the first has no comma, and the second is empty or starts with one.
* **Ascending** passes its strings to another function. It always ends and never panics, also for a piece length of zero or less.
* **Chunks** counts pieces of n bytes. A negative n panics at the first slice expression. For n = 0 the loop never ends, so no amount of fuel is enough.

The contracts cover linux/386 and linux/amd64.

## How it works

A Go string never changes, so the loop keeps it like a number. The model is a list of bytes. A slice expression in a loop has the same bounds check as one outside a loop, and it panics in the same cases.

A function without a loop can take strings when a loop calls it, as long as it cannot panic and returns one number or Boolean. [Milestone 62](milestone-62.md) drops these two limits.

No IR operation or wire version was added. The 64 frozen models did not change.

## Remaining rejections

Vergo accepts every probe of this suite now. [Milestone 70](milestone-70.md) added calls to functions with loops, from a loop or several in a row. [Milestone 76](milestone-76.md) added slices that a loop shortens at the end, such as `b = b[:len(b)-1]`.

## Effect on the benchmarks

On the [32-module benchmark](../../module-coverage.md), accepted functions rise from 425 to 445 of 5,476. Most are small parsers in gjson, x/mod/semver and websocket. Lean confirmed that the generated model agrees with the extracted code for all of them, on both platforms. The [rules benchmark](../../rule-coverage.md) does not change.

## Checks

The oracle compares 336 compiled Go observations per architecture with fresh and JSON-restored evaluation, then with executable and interpreted Lean. Each also runs with one unit of fuel too few. They include invalid UTF-8, empty strings and slice expressions that panic. Each target has a source challenge that the frozen contract rejects.

With Lean 4.22.0 and Go 1.26.12 or 1.27.5 on PATH, run

```sh
go test -count=1 ./internal/core -run 'TestScanning'
go test -count=1 ./cmd/vergo -run 'TestConformance/m58'
```
