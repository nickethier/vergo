# Milestone 63 — Functions that build slices
Historical, not current behavior.

[Go functions](../../../testdata/conformance/m63_built/probes.go) · [Rejected functions](../../../testdata/conformance/m63_built/rejected.go) · [Contracts and proofs](../../../testdata/conformance/m63_built/verify/) · [Conformance suite](../../../testdata/conformance/m63_built/suite.yaml) · [Memory rules](../../../internal/core/built_slices.go) · [Differential test](../../../internal/core/built_slices_test.go)

Everyday helpers make a slice, append to it in a loop and return it. Vergo could read slices but not make them. It now accepts `make`, slice literals and `append`, for slices of numbers, strings, Booleans and structs. A loop can keep such slices from one pass to the next, and a function can return them.

## What the proofs establish

* **Evens** keeps the even numbers. The result is exactly those numbers in their order.
* **Keep** filters a slice of structs and counts what it drops. The kept and dropped items add up to all items.
* **Split** cuts a string at a separator. The parts, joined by the separator, make up the string, and no part contains the separator.
* **Flags** calls `make` with its argument. A negative length panics, and any other gives that many false values.

Evens, Keep and Split never panic, and one pass per element plus one is enough. The contracts cover linux/386 and linux/amd64.

## Why a list is enough

The model of such a slice is the list of its elements. A Go slice is more than that: it points to memory, has a capacity and can share both with other slices. The model is right only if no accepted program can tell the difference. `checkOwnedSlices` checks this on the IR, after lowering, so forged IR cannot avoid it.

**Shared memory and spare capacity.** `append(a, x)` writes the cell after the last element of `a` when there is room. No element of `a` changes, but another append to `a` writes the same cell:

```go
a := make([]int, 1, 4)
b := append(a, 1)
c := append(a, 2) // b[1] is now 2
```

Three rules exclude this, whatever the capacity is.

- Append extends only a slice that the function made, or that it got from a function that made it and kept no other way to reach it. A part of another slice does not qualify. Since [Milestone 65](milestone-65.md), an argument or a field does, under an assumption that the report states.
- No path appends twice to the same slice. An append with an unused result counts too. A slice literal and a nil slice have no spare capacity, so append always copies them.
- When a loop keeps two slices from one pass to the next, or a function returns two, neither can be extended later if they may share memory.

A function can return its argument, or a slice from a field. The caller can only read that slice.

**Nil and empty.** Both are the empty list. Comparing a slice with nil stays rejected, so the model never decides the difference.

**Size.** `make([]T, n, m)` panics unless `0 ≤ n ≤ m`, as in Go. Go also panics, or stops the program, when a size is too large to allocate. The model does not describe that.

The report states what the model leaves out under `built_slices`.

## Remaining rejections

| Probe | Use |
|---|---|
| Two, Unused | Two appends to one slice |
| Behind | An append to a slice that another loop variable may share |
| Shared | Appends to two results that share memory |
| Reuse | An append to `xs[:0]` in a loop that still reads xs. Since [milestone 124](milestone-124.md), it works |
| Missing | Comparison with nil |

Also rejected are slices of slices, and slices made in a function that writes a slice argument.

## Effect on the benchmarks

On the [32-module benchmark](../../module-coverage.md), accepted functions rise from 470 to 486 of 5,476. Lean confirmed that the generated model agrees with the extracted code for fifteen of the sixteen, on both platforms. The other needs a change that merged later, and was not checked this way. Most other functions that append do so to an argument or a field.

The [rules benchmark](../../rule-coverage.md) gains four rules about slices. Vergo proves the two about functions that build one. The other two need an append to a field and a method on a named slice.

`vergo verify` proves eight true rules about such functions and none of three false ones.

No IR version changed. The 64 frozen models did not change.

## Checks

The oracle calls nineteen compiled Go functions with every combination of a few boundary inputs, such as nil and empty slices, negative sizes and invalid UTF-8. It compares them with the evaluator, before and after a JSON round trip, and with executable and interpreted Lean, on linux/386 and linux/amd64. It also checks that one unit of fuel less is too little. Forged IR with a second append, an append to an argument or a missing check is rejected. Each target has a source challenge that the frozen contract rejects.

With Lean 4.22.0 and Go 1.26.12 or 1.27.5 on PATH, run

```sh
go test -count=1 ./internal/core -run 'TestBuiltSlice'
go test -count=1 ./cmd/vergo -run 'TestBuiltSliceRules|TestConformance/m63'
```
