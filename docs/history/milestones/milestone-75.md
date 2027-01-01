# Milestone 75 — Writes to new slices, and parts of slices
Historical, not current behavior.

[Go functions](../../../testdata/conformance/m75_writes/probes.go) · [Rejected functions](../../../testdata/conformance/m75_writes/rejected.go) · [Contracts and proofs](../../../testdata/conformance/m75_writes/verify/) · [Conformance suite](../../../testdata/conformance/m75_writes/suite.yaml) · [Memory rules](../../../internal/core/built_slices.go) · [Differential test](../../../internal/core/built_slices_test.go)

[Milestone 63](milestone-63.md) lets a function build a slice with `append`. Many helpers know the length in advance, so they call `make` and fill the slice by index. Others skip the first element with `xs[1:]`. Vergo now accepts both, for slices of numbers, strings, Booleans and structs.

## What the proofs establish

* **Doubled** fills a slice of the same length in a loop. The result is twice each element in their order, and no index is out of range.
* **Swapped** exchanges the two elements of a literal, which reads both before it writes either.
* **Rest** returns `xs[n:]`. The result is what follows the first n elements, and any n outside 0 to the length panics.

The contracts cover linux/386 and linux/amd64.

## Why a list is still enough

A write changes memory, but the model of a slice is the list of its elements. The model gives the slice a new list at each write. That is right only if no other name for the same memory is read later.

**On the Go code.** A function can write an element only of a slice that it made with `make` or a literal. No write may follow a point where something else can hold the slice, such as another variable, a part of it, the result of an append or a struct. A write to a field, as in `out[i].N = x`, replaces the element by a copy with another value in that field. An address such as `p := &out[0]` always leads to the current element. Returning the slice after the last write is fine.

**On the IR.** `checkOwnedSlices` repeats the check, so forged IR cannot avoid it. A write counts like an append: it needs a slice that the function made and that no other slot or result can hold, and no path changes one version of a slice twice. A path that ends may not return or keep an older version of a slice that was written.

**Capacity.** Go checks the upper bound of `s[a:b]` against the capacity, not the length, so `s[:n]` can bring back elements that the list does not have. The model checks the length. [Milestone 76](milestone-76.md) accepts such bounds and describes the difference.

## Remaining rejections

| Probe | Use |
|---|---|
| Prefix | A read of an element after an append to the part before it |
| Overlap, Copied, Both, Either | A write after a second name for the memory exists |
| Hidden | A write after a method stored the slice in a struct |

Writes to an argument are also rejected, except for slices of numbers and [slices that a struct holds](milestone-95.md). So are writes to an element of an array inside an element.

## Effect on the benchmarks

The [rules benchmark](../../rule-coverage.md) gains a rule about a function that fills a slice and one about a function that splits a queue into its first element and the rest. Vergo proves both. For the second, the standard proofs learned the length of a part of a slice or string.

`vergo verify` proves five more true rules about such functions in the tests, and none of two false ones.

The 64 frozen models did not change.

## Checks

The oracle calls thirteen more compiled Go functions with every combination of a few boundary inputs, such as nil and empty slices, negative sizes and bounds past the end. It compares them with the evaluator, before and after a JSON round trip, and with executable and interpreted Lean, on linux/386 and linux/amd64. Forged IR that keeps an old version of a written slice or writes to an argument is rejected. Each target has a source challenge that the frozen contract rejects.

With Lean 4.22.0 and Go 1.26.12 or 1.27.5 on PATH, run

```sh
go test -count=1 ./internal/core -run 'TestBuiltSlice|TestSliceWrite'
go test -count=1 ./cmd/vergo -run 'TestBuiltSliceRules|TestConformance/m75'
```
