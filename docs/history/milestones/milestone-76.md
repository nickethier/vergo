# Milestone 76 — Shorter slices
Historical, not current behavior.

[Go functions](../../../testdata/conformance/m76_shorter/probes.go) · [Rejected functions](../../../testdata/conformance/m76_shorter/rejected.go) · [Contracts and proofs](../../../testdata/conformance/m76_shorter/verify/) · [Conformance suite](../../../testdata/conformance/m76_shorter/suite.yaml) · [Memory rules](../../../internal/core/slice_ownership.go) · [Differential test](../../../internal/core/shorter_test.go)

Go code shortens a slice to take the top off a stack, to return one page of a list, to remove an element or to reuse a buffer. Vergo now accepts `xs[:n]` for every slice that it models, and an append to the shorter slice.

## What the proofs establish

* **Stack.Pop** takes the last number off and keeps the others in their order. An empty stack stays as it is.
* **Replace** pops one number and pushes another. Only the number on top changes.
* **Page** returns at most `limit` items from `offset` on. It never panics, even when `offset + limit` does not fit an int.
* **Remove**, which is `append(xs[:i], xs[i+1:]...)`, takes out the element at i. Any other i panics.

The contracts cover linux/386 and linux/amd64.

## Appends that write over elements

The slice `xs[:1]` shares its memory with `xs`, so `append(xs[:1], 9)` changes `xs[1]`. The model of a slice is the list of its elements, and it does not show that change. So nothing may read the elements of `xs` after the append.

`checkOwnedSlices` follows each path in the order in which Go runs it. An append to a shorter slice, or a write to an element, marks every slice that it was made from. After that, the function may not read an element of a marked slice, return it, or keep it for the next visit of a loop. This also covers slices that went through a call: the summary of a function says which inputs its results may be shorter than, and which inputs it may write over.

When the memory comes from an argument, the caller may see the change. The report names it:

> Remove may append to arg0 after shortening it, which overwrites its elements. No other slice may use its memory. The model does not show the change to the caller.

A loop can append to the same argument at each visit. The result of an earlier visit then shares memory with the new one, so the function may not use it any more. [Milestone 65](milestone-65.md) did not describe this case.

A function is checked as if its arguments shared nothing. So a call is rejected when the function may append to one argument and that would overwrite elements of another, as in `f(xs, xs[:1])`.

## Bounds

Go checks the upper bound of `xs[:n]` against the capacity, and the model checks it against the length. If n is at most the length, both agree. Otherwise the model panics, and Go may return elements that the list does not have. A proof that a function does not panic therefore holds for Go too. A contract that says when the function panics does not have to hold, so the report says:

> In a slice expression such as s[:n], the model of Remove panics when n is past the length. Go allows n up to the capacity, so a panic there may not happen.

The report leaves this out for bounds such as `len(xs)-1` and 0, and for slices without spare capacity.

## Remaining rejections

| Probe | Use |
|---|---|
| Filter | `out := xs[:0]`, then appends in a loop that still reads xs. Since [milestone 124](milestone-124.md), it works |
| Original, Head, Rest, Tail | A read of elements that an append may have changed |
| [Unused, Used, Method, Called, Branch](../../../internal/core/stale_elements_test.go) | `p := &xs[0]`, then an append that overwrites the element, then a read of `p` |
| Literal, Kept | A read of a slice literal after a call shortened it and appended to it |
| Snapshot | A copy of a stack that is read after the original changed |
| Lagging, Behind | A result from an earlier visit of a loop, after another append to the same argument |
| Overlap, Through, Fields | A call that may append to one argument and so overwrite elements of another |

Filter would be right, because it never writes an element that it has not read. Vergo did not know that before milestone 124.

## Effect on the benchmarks

On the [32-module benchmark](../../module-coverage.md), accepted functions rise by 74, from 602 to 676 of 5,476, together with milestones [65](milestone-65.md), [74](milestone-74.md) and [75](milestone-75.md), which came in the same change. Lean confirmed that the generated model agrees with the extracted code for all of them on linux/amd64, and for all but one on linux/386, where Vergo rejects the int64 size that it passes to `make`. The [rules benchmark](../../rule-coverage.md) gains a rule about undoing the last step, which Vergo proves. The standard proofs learned the length of an append and which element is at an index after it.

In the tests, `vergo verify` proves four more rules about a stack, a page and the removal of an element, and finds a failing input for two false ones.

The 64 frozen models did not change.

## Checks

The oracle calls thirteen compiled Go functions with every combination of a few boundary inputs, such as empty slices and bounds past the end. The arguments have no spare capacity, so Go panics exactly where the model does. It compares them with the evaluator, before and after a JSON round trip, and with executable and interpreted Lean, on linux/386 and linux/amd64. Each target has a source challenge that the frozen contract rejects.

With Lean 4.22.0 and Go 1.26.12 or 1.27.5 on PATH, run

```sh
go test -count=1 ./internal/core -run 'TestShorter|TestBuiltSliceTampering'
go test -count=1 ./cmd/vergo -run 'TestBuiltSliceRules|TestConformance/m76'
```
