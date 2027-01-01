# Milestone 47 — Strings, arrays and slices as struct fields
Historical, not current behavior.

[Go methods](../../../testdata/conformance/m47_fields/probes.go) · [Contracts and proofs](../../../testdata/conformance/m47_fields/verify/) · [Conformance suite](../../../testdata/conformance/m47_fields/suite.yaml) · [Differential test](../../../internal/core/collection_fields_test.go)

A method can now use fields that are strings, or arrays and slices of integers. `Lexer.Next` reads a byte of its input string and advances a position. Before this milestone, Vergo skipped the string and rejected the method for using it.

## What the proofs establish

* **Lexer.Next** returns the byte at the position and advances by one. At the end of the input it returns zero and changes nothing. A negative position panics.
* **Lexer.Top** returns the last element of a slice, or zero when the slice is empty. It calls another method for the test.
* **Lexer.Mark** adds one to an array element and returns it. The other elements and fields keep their values. An index outside the array panics.
* **Label.Same** compares two structs with `==`. The result is true exactly when their strings and arrays are equal.
* **Label.Retag** changes an array element in a copy.

The contracts cover every receiver whose string and slice lengths fit in a Go int, on linux/386 and linux/amd64.

## Why a slice needs its own rule

The model copies the contents of every field. For a string or an array that matches Go. A slice is different, because it can share memory with other fields:

```go
b.data = b.small[:]
b.small[0] = 5 // b.data[0] is now 5
```

A model with separate copies would keep the old value of `b.data[0]`. Vergo rejects code that could make such a difference visible:

| Code | Decision |
|---|---|
| Write through a slice field | Reject. Any other holder of the slice would see the write. |
| Write an array in the receiver, beside a slice of the same element type | Reject. The slice may point into the array. |
| Write an array when a struct argument has such a slice | Reject, for the same reason |
| Write an array beside slices of other element types | Accept. Go cannot make them overlap without `unsafe`. |
| Write an array in a value receiver or a local copy | Accept. The copy is new memory that no slice points to. |
| Slice an array field, as in `b.small[:]` | Reject. The address leaves the checked code. |

Both the Go frontend and the validator apply the array rule. It looks at types, not at how a caller built the struct, so some safe methods are rejected too.

## Model boundary

Slice elements must stay unchanged during the call, and the model cannot tell a nil slice from an empty one. A comparison with nil is therefore rejected. Every report on a struct with a slice states both points under `slice_fields`.

A writing method can now panic, for example on an index out of range. The model then says only that it panicked, not which fields it had already written. The report states this under `receiver_panic`.

These stay outside: elements that are not integers, `cap`, `append`, slicing a slice, and arrays above the size limit of the model. At this milestone read-only pointer methods still returned one scalar. [Milestone 48](milestone-48.md) lifts that limit.

On the [32-module benchmark](../../module-coverage.md), accepted functions rise from 238 to 277 of 5,476.

## Checks

The oracle compares 54 compiled Go observations per architecture with fresh and JSON-restored evaluation, then with executable and interpreted Lean. They include empty and non-ASCII strings, counter overflow, negative and one-past-the-end indices. A native test shows the shared memory that the array rule guards against. Forged IR that puts such a slice in the receiver or an argument, drops a bounds check or compares slices fails validation. Each target has a source challenge that the frozen contract rejects.

With Lean 4.22.0 and Go 1.26.12 or 1.27.5 on PATH, run

```sh
go test -count=1 ./internal/core -run 'TestCollectionField'
go test -count=1 ./cmd/vergo -run 'TestConformance/m47'
```
