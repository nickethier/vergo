# Milestone 53 — Use the result of a loop
Historical, not current behavior.

[Go source](../../../internal/core/testdata/looporacle/results.go) · [Differential test](../../../internal/core/loop_result_test.go) · [Lowering](../../../internal/core/loop_call.go)

A function could call another function with a loop only to return its result, or to compute one value from it. Vergo rejected `len(xs) != 0 || Sum(xs) == 0`, and it rejected any use of a function that returns from inside its loop. Most rules about loops look like that. Now a caller without a loop of its own can call one such function anywhere and use the result in branches, in later checks and more than once.

## How it works

The two functions become one machine with the variables of the called loop. Each place where the called function returns continues with the rest of the caller, using that result. A call that a branch skips costs no fuel, and returning costs none either.

The rest of the caller, or an argument, may use a value that was checked before the call, such as an element. Each pass repeats those checks, because the model accepts an element only where its bounds were checked. They are about inputs, which cannot change, so they cannot fail the second time.

Vergo's evaluator still runs the two functions separately, so it is an independent check of the combined machine. As with [Milestone 29](milestone-29.md), combining them is a trusted step. The agreement proof covers the combined machine.

A Go rule no longer uses the older models for loops over `[]uint64`, which have their own fuel and could not be combined. Ordinary targets keep them, so published contracts and proofs do not change.

## Limits

These are still rejected.

- Two calls to functions with loops, also when only one of them runs.
- A caller with its own loop that uses the result outside the cases in Milestone 29.
- A call whose result is not used.
- A function with a loop that returns more than one result.

## Checks

The oracle compares compiled Go, the evaluator before and after a JSON round trip, and executable and interpreted Lean. It covers both architectures, empty slices, elements that do not exist, skipped calls, returns before, inside and after the loop, and one unit of fuel too few.

In the [rules benchmark](../../rule-coverage.md), `RuleSumEmpty` and `RuleBackoffCapped` go from blocked to proved. On the [32-module benchmark](../../module-coverage.md) the number of accepted functions does not change.

With Lean 4.22.0 on PATH, run

```sh
go test -count=1 ./internal/core -run 'TestLoopResult|TestLoopCall'
go test -count=1 ./cmd/vergo -run 'TestLoopRules'
```
