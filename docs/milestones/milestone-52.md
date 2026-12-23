# Milestone 52 — Errors from fmt.Errorf and package variables

[Go functions](../../testdata/conformance/m52_wrapping/probes.go) · [Rejected functions](../../testdata/conformance/m52_wrapping/rejected.go) · [Contracts and proofs](../../testdata/conformance/m52_wrapping/verify/) · [Conformance suite](../../testdata/conformance/m52_wrapping/suite.yaml) · [Error formatting](../../internal/core/error_format.go) · [Differential test](../../internal/core/error_format_test.go)

Most Go code builds errors with `fmt.Errorf("parse: %w", err)` or returns a variable such as `ErrInsufficient`. Vergo rejected both. It now accepts them, and still models only whether the error is nil.

## What the proofs establish

* **Account.Withdraw** returns an error exactly when the account is closed, the amount is not positive or the balance is too small. The balance then stays as it was.
* **ParsePort** wraps the error of a helper. The error is nil exactly for ports from 1 to 65535, and the result is then the port.
* **Wrap** returns an error even when it wraps a nil one, as Go does.
* **Audit** formats a whole struct, including a field with its own String method.
* **Share** computes an argument that can panic. The panic stays in the model.
* **Drain** builds an error inside a loop. One visit for each step and one more are enough.

The contracts cover linux/386 and linux/amd64.

## When formatting is harmless

`fmt.Errorf` always returns a non-nil error, but it can run code of the program first. It calls the `Error`, `String`, `GoString` and `Format` methods of its arguments and of the values they contain. Such a method can loop forever or change a variable. `Counts` in the rejected functions does change one, and a native test shows it.

Vergo therefore checks the type of every argument, whatever the format string says:

* Numbers, Booleans, strings, and structs, arrays and slices of them are plain data.
* A type with a formatting method is accepted only when Vergo can model the whole method, and the model has no panic, no loop, no write and no trusted step of its own.
* An error argument is accepted when Vergo models it. It was then made by `errors.New` or `fmt.Errorf`, and their Error methods return a stored string.
* Pointers, maps, interfaces, functions, channels and recursive types are rejected.

Go stores the arguments in an array. Vergo drops that array only when nothing except the call can reach it. The expressions that compute the arguments stay in the model.

## When a package variable is an error

A variable counts as a non-nil error when its declaration sets it with `errors.New` or `fmt.Errorf`, and every other use in its package is a plain read. Vergo looks at all functions of the package, including methods of generic types, function literals and `init`. A write or an address taken anywhere disqualifies the variable.

## Trusted steps

Verification reports two new assumptions where they apply:

* `fmt.Errorf` returns a non-nil error and changes nothing else.
* No other package changes the variable, and package initialization has finished. Another package could assign an exported variable such as `io.EOF`, and Vergo does not look for that.

No IR operation or wire version was added, and existing models do not change.

## Remaining rejections

| Probe | Use |
|---|---|
| Counts, Formats | An argument whose method changes a variable |
| Hangs, Nested | An argument, or a field of one, whose method never returns |
| Recurses | A String method that formats its own receiver |
| Waits | `time.Duration`, whose String method has a loop |
| Other | An error of a custom type |
| Passed | A slice of arguments, as in `fmt.Errorf(format, args...)` |
| Counter.Order | A field read next to an argument that changes the field |
| ReadCleared, ReadGeneric, ReadLiteral, ReadInit | A variable that a function, a generic method, a function literal or `init` changes |
| ReadAddress | A variable whose address is taken |
| ReadNever, ReadAlias, ReadOwn | A variable that is never set, copies another one, or holds a custom error |
| Is | Equality between two errors |

A generic function that calls `fmt.Errorf` is also rejected.

## Effect on the benchmarks

On the [32-module benchmark](../module-coverage.md), accepted functions rise only from 390 to 393 of 5,476. Lean confirmed that the generated model agrees with the extracted code for all three. Building an error now blocks 194 functions instead of 539, but nearly all the others have another blocker too.

In the [rules benchmark](../rule-coverage.md), `RuleWithdrawNeverNegative` goes from blocked to proved, which settles 11 of 21 rules. `RuleParsePort` goes from blocked to unproved. Vergo now models it. The automatic proofs do not settle that a port keeps its value when it is converted to `uint16` and back, and they fail the same way without any error in the rule.

## Checks

The oracle compares 147 compiled Go observations per architecture with fresh and JSON-restored evaluation, then with executable and interpreted Lean. They include the smallest and largest integers, a panic in an argument, and loops with one unit of fuel too few. Each target has a source challenge that the frozen contract rejects. A restored model with an unknown trusted step is rejected.

With Lean 4.22.0 and Go 1.26.12 or 1.27.5 on PATH, run

```sh
go test -count=1 ./internal/core -run 'TestErrorFormat'
go test -count=1 ./cmd/vergo -run 'TestConformance/m52'
```
