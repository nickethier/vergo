# Milestone 45 — Error results

[Go functions](../../testdata/conformance/m45_errors/probes.go) · [Contracts and proofs](../../testdata/conformance/m45_errors/verify/) · [Conformance suite](../../testdata/conformance/m45_errors/suite.yaml) · [Error lowering](../../internal/core/error_flag.go)

A function that returns an `error` is now a scan candidate when the rest of its body is supported. The result is a Lean `Bool`: `true` when the Go error is non-nil and `false` when it is nil. For example, `Percent(101)` returns `(0, true)` and `Percent(40)` returns `(60, false)`.

## What the proofs establish

* **Divide** returns a non-nil error exactly for a zero divisor, never panics, and otherwise returns the quotient.
* **Percent** returns the error of its helper `inRange`. A nil error implies the input was between 0 and 100. A non-nil error comes with zero.
* **Allowed** returns `inRange(n) == nil` as a value, and is true exactly for inputs between 0 and 100.
* **Window.Validate** has an error as its only result. It is nil exactly when Low is at most High.
* **First** guards `xs[0]`. It never panics, and its error is non-nil exactly for an empty slice.
* **Drain** returns an error from inside a loop, exactly when the countdown meets a nonzero stop value. Every budget above the initial count is sufficient.
* **Nonzero** returns a non-nil error exactly when some element of a slice is zero, for every length that fits a Go int.

## Model boundary

Extraction already reduced an error to the flag `error.nonNil`. The word-level and loop models already represented it as `Bool`, and the ordinary function model rejected it at rendering. That model now uses the same representation. Two boundaries were also extended to accept the flag among their results: acyclic reads of one slice, and generic loops. A loop body can call `errors.New` and format its message with `strconv.Itoa` and concatenation. No wire version or IR operation was added.

**Trusted steps.** `errors.New` returns a non-nil error. `strconv.Itoa` and the concatenation of a discarded message are total. Extraction erases these calls, and verification reports each assumption. The message, dynamic type and identity of an error are not modeled, so a contract cannot mention them.

A flag stays a result. Validation rejects it as an input, a loop slot or a record field, and it can only be compared with nil.

## Remaining rejections

| Probe | Use | Feature reported by scan |
|---|---|---|
| Formatted | `fmt.Errorf`, whose variadic arguments are stored in a local array | `type.pointer` |
| Sentinel | A package variable such as `var errSmall = errors.New(...)` | `decl.global` |
| Same | Equality between two errors | `type.error` |
| Text | A call to `Error()` | `type.error` |
| Accepts | An error parameter | `type.error` |
| Carried | An error that stays live across loop iterations | `type.error` |
| Each | A helper with an error result called inside a loop | `func.call` |

Custom error types are also rejected.

This does not yet unlock code in the standard library. A scan of the non-internal packages of Go 1.27.5 on linux/amd64 reports 725 candidates before and after the change. Fifteen of them return an error and were already accepted through other models. Functions with a trailing error result and a supported signature are most often blocked next by an unsupported callee (201), then a package variable such as an error sentinel (55) and local storage such as the arguments of `fmt.Errorf` (47). These are first blockers, not unlock counts.

## Checks

The [oracle](../../internal/core/error_result_test.go) runs all seven functions natively on linux/386 and linux/amd64. It compares `err != nil` with fresh and JSON-restored evaluation, then with executable and interpreted Lean. Loops are also checked one visit short. Each function is observed with both outcomes. A forged IR with an error input, an error loop slot or a comparison between two errors is rejected.

Each target has a source challenge. Four of them drop or add an error, and the frozen contract rejects each one. Allowed inverts its nil check. Two [executable-only mutations](../../internal/core/control_mutation_test.go) clear the flag in the rendered model of Percent and Drain and must break agreement. `vergo conform` also compares error results with compiled Go.

With Lean 4.22.0 and Go 1.26.12 or 1.27.5 on PATH, run

```sh
go test -count=1 ./internal/core -run 'TestErrorResults|TestErrorFlagBoundary|TestControlAgreementMutants/lost_(error_flag|loop_error)'
go test -count=1 ./cmd/vergo -run 'TestConformance/m45|TestConformErrorResults'
```
