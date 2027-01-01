# Milestone 65 — Appends to fields and arguments
Historical, not current behavior.

[Go functions](../../../testdata/conformance/m65_appends/probes.go) · [Rejected functions](../../../testdata/conformance/m65_appends/rejected.go) · [Contracts and proofs](../../../testdata/conformance/m65_appends/verify/) · [Conformance suite](../../../testdata/conformance/m65_appends/suite.yaml) · [Memory rules](../../../internal/core/slice_ownership.go) · [Differential test](../../../internal/core/appends_test.go)

[Milestone 63](milestone-63.md) lets a function append to a slice that it made. Go code more often extends a slice that it got from somewhere else: `c.Items = append(c.Items, item)` in a method, or `return append(dst, x)` in a function that fills a buffer. Vergo now accepts both. A struct field can be a slice of strings, Booleans or structs, not only of numbers, and a pointer method can make slices.

## What the proofs establish

* **Cart.Add** puts the item at the end, keeps the earlier ones and adds its count to the total, unless the total wraps around.
* **Cart.Note** appends every element of its argument in a loop. The notes follow the earlier ones in their order, and no other field changes.
* **Start** calls Add twice on a cart of its own. The cart then holds both items.
* **Quoted** extends a buffer through a helper. The buffer keeps its contents, followed by the text between quotes.

The contracts cover linux/386 and linux/amd64.

## The assumption

`append(dst, x)` writes the memory after the last element of dst when there is room. The function cannot know who else uses that memory. If the caller holds a longer slice of the same array, the append changes it:

```go
all := []int{1, 2, 3}
head := all[:1]
head = append(head, 9) // all is now 1, 9, 3
```

So the report of a function that appends to an argument, or to a field of one, says so:

> Cart.Add may append to arg0.Items in place. No other slice may reach the memory between its length and its capacity.

Only the function that is verified assumes this. When it calls another function that appends to an argument, Vergo checks what that function needs.

## The check

`checkOwnedSlices` works out for each slot and result whether the function owns the slice, and which inputs the slice may come from. This covers fields too, so a method that extends one field does not affect the others. A function's summary lists the inputs that it may extend.

- A call counts as an append to each of those inputs. The rule that no path appends twice to the same slice then covers calls, also when a function may return its argument unchanged.
- Two copies of a struct share the memory of their slices. Extending the same field in both is rejected.
- When two fields or results may share memory, neither can be extended.
- A slice in an element of another slice cannot be extended.
- A field of a struct that also contains an array of the same element type cannot be extended. The slice could be part of that array, as after `b.data = b.small[:0]`.
- A method cannot write its receiver while it has a slice whose elements may contain the receiver.

Writes such as `out[i] = x` to an argument are still rejected, because the caller sees them. [Milestone 95](milestone-95.md) later added writes to a slice in a field.

## Remaining rejections

| Probe | Use |
|---|---|
| Forks, Calls, Mixed, Returned | Two appends to one argument, also through calls |
| Copies, Values | Appends to two copies of a struct |
| Shared | An append to a field that another field may share. Since [milestone 124](milestone-124.md), it works if only one of them grows |
| Element | An append to a slice inside an element. Since [milestone 124](milestone-124.md), it works |
| Written | A write to an element of an argument |
| Buffer.Push | An append that may write an array in the same struct |
| Item.Move | A method on a struct that a slice may contain |

A function also cannot take a pointer to a struct with a slice of strings, Booleans or structs, except as the receiver of a method.

## Effect on the benchmarks

[Milestone 76](milestone-76.md) counts the functions that Vergo newly accepts on the [32-module benchmark](../../module-coverage.md). Most of them append to an argument. In the [rules benchmark](../../rule-coverage.md), Vergo now proves `RuleCartAdd`, the rule about a method that appends to a field.

The model of a struct now includes its slices of strings, Booleans and structs, which Vergo used to leave out. A contract that builds such a struct has to give the new fields a value. The 64 frozen models did not change.

## Checks

The oracle calls seventeen compiled Go functions with every combination of a few boundary inputs, including slices with spare capacity that Go extends in place. It compares them with the evaluator, before and after a JSON round trip, and with executable and interpreted Lean, on linux/386 and linux/amd64. Forged IR with two appends to an argument, or a write to an extended argument, is rejected. Each target has a source challenge that the frozen contract rejects.

With Lean 4.22.0 and Go 1.26.12 or 1.27.5 on PATH, run

```sh
go test -count=1 ./internal/core -run 'TestAppend'
go test -count=1 ./cmd/vergo -run 'TestBuiltSliceRules|TestConformance/m65'
```
