# Milestone 77 — Split a string
Historical, not current behavior.

[Go functions](../../../testdata/conformance/m77_split/probes.go) · [Rejected functions](../../../testdata/conformance/m77_split/rejected.go) · [Contracts and proofs](../../../testdata/conformance/m77_split/verify/) · [Conformance suite](../../../testdata/conformance/m77_split/suite.yaml) · [Calls](../../../internal/core/composition.go) · [Fixed arguments](../../../internal/core/search.go) · [Differential test](../../../internal/core/splits_test.go)

Code that reads a line of text often starts with `parts := strings.Split(line, ":")`, then looks at `len(parts)` and `parts[0]`. Vergo rejected this. It now accepts `strings.Split`, `SplitN` and `SplitAfter` when the separator is a constant of one byte. [Milestone 90](milestone-90.md) adds longer ones. The result can be used like any other slice, also in a loop over the parts that splits each part again.

More generally, a function can use a slice that a function with a loop made, and a loop can pass slices to the functions that it calls, also when these can panic.

## What the proofs establish

* **Setting** cuts a line at its first equals sign with `strings.SplitN(line, "=", 2)`. It succeeds exactly when the line has an equals sign. Then the line is the key, the sign and the value, and the key has no equals sign.
* **Parts** returns `len(strings.Split(record, ":"))`, which is one more than the number of colons.

Both contracts also say how much fuel is enough, for strings a little shorter than 2^31 bytes. They cover linux/386 and linux/amd64.

## How it works

Vergo translates the Go source of `strings.Split`. The source looks for the separator with the same searches as `strings.Index` and `strings.Count`, so reports state the assumption of [Milestone 60](milestone-60.md) about them. There is no new assumption.

An empty separator makes `Split` call another function, which cuts the string into characters and is not supported. With a constant separator that call is never reached. Vergo already left out such branches in functions without a loop, and now does so in functions with one.

The rules of [Milestone 65](milestone-65.md) and [Milestone 76](milestone-76.md) about shared memory also hold for a function that appends to its argument in a loop. A caller may not use elements that such a call may have overwritten.

## Remaining rejections

| Probe | Use |
|---|---|
| Both | Two calls that append to the same argument |
| Lagging, Behind | A read of elements that a later call may have overwritten |
| Variable | A separator that is an input |

`strings.Fields` takes a function as an argument inside the library, and `strings.Join` uses a `strings.Builder` in a loop. Neither works yet.

`vergo verify` proves many [Go rules about split strings](../../rules.md#rules-that-split-strings), such as one that joins the parts again. It has no automatic proof for `SplitAfter`.

## Effect on the benchmarks

On the [32-module benchmark](../../module-coverage.md), accepted functions rise by 37, from 676 to 713 of 5,476. Most of them append to a slice of bytes by calling a function with a loop. Lean confirmed that the generated model agrees with the extracted code for all 37, on linux/386 and linux/amd64. The [rules benchmark](../../rule-coverage.md) gains a rule about a label with two parts, which Vergo proves.

The 64 frozen models did not change.

## Checks

The oracle calls eleven compiled Go functions with strings such as an empty one, a lone separator, and one that is not valid UTF-8. It compares them with the evaluator, before and after a JSON round trip, and with executable and interpreted Lean, on linux/386 and linux/amd64. Each function also runs with one unit of fuel too few. Each target has a source challenge that the frozen contract rejects.

With Lean 4.22.0 and Go 1.26.12 or 1.27.5 on PATH, run

```sh
go test -count=1 ./internal/core -run 'TestSplit'
go test -count=1 ./cmd/vergo -run 'TestConformance/m77'
```
