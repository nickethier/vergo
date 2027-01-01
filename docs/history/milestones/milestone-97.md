# Milestone 97 — Pointer methods on a struct in a field
Historical, not current behavior.

[Go functions](../../../testdata/conformance/m97_parts/probes.go) · [Rejected functions](../../../testdata/conformance/m97_parts/rejected.go) · [Contracts and proofs](../../../testdata/conformance/m97_parts/verify/) · [Conformance suite](../../../testdata/conformance/m97_parts/suite.yaml) · [Calls](../../../internal/core/struct_parts.go) · [Differential test](../../../internal/core/struct_parts_test.go)

A type that does one job often sits inside a larger one, such as a cursor in a decoder:

```go
func (d *Decoder) Next() (byte, error) {
	b, err := d.In.ReadByte() // changes d.In
	if err != nil {
		return 0, err
	}
	d.Count++
	return b, nil
}
```

Vergo rejected this, because `ReadByte` gets a pointer into the middle of `d`. It now follows such a call.

## What the proofs establish

* **Next** returns an error at the end of the data and leaves the decoder alone. For a decoder at the start of its data, it returns the first byte, moves by one and counts one.
* **Skip** leaves the cursor alone if it returns false, and never changes the data.
* **Handed** passes the address of the field to two functions, which move the same cursor one after the other.
* **Deep** reads from two cursors at different depths of one struct. Neither moves the other.

The contracts cover linux/386 and linux/amd64.

## The model

The called method is copied, as for [functions used as values](milestone-94.md). The copy gets the outer struct in place of the pointer to the field, and says `owner.In` where the original says `c`. For `func (c *Cursor) next() byte { b := c.Data[c.At]; c.At++; return b }` it is

```go
func next(owner *Decoder) byte { _ = &owner.In; b := owner.In.Data[owner.In.At]; owner.In.At++; return b }
```

Only one struct is left, which one function lends to another as in [Milestone 83](milestone-83.md). The model of the caller therefore gets the whole outer struct back from the call. The same happens if the copied method calls others on its receiver or passes it on.

## Why this is sound

* The copy is ordinary Go. The checks for writes, lent structs and panics apply to it without a change.
* Go panics for a nil outer pointer before the call, even if the method never uses its receiver. The first statement of the copy does the same.
* The path from the outer struct to the field goes through structs only. A pointer on the way would be a second way to reach the field, so Vergo rejects it.
* Two pointers into one struct would both become the outer struct. The rule that a call cannot get one struct twice rejects that, also for two different fields.
* A function that sets the parameter to another pointer, or shares it with a function literal, is not copied.

Vergo uses the copies only for a function that no other model accepts.

## Model boundary

| Probe | Use |
|---|---|
| Both.Copy, Both.Same, Decoder.Whole | Two pointers into the same struct |
| Decoder.Kept, Decoder.Chosen | A pointer to the field that is kept in a variable |
| Decoder.Changed | A parameter that the called function sets to another pointer |
| Holder.Next | A field behind a pointer |
| Element | A struct in a slice |
| Unordered | A field read and a call in one expression, which Go does not order |
| Text.Add, Guarded.Try | `strings.Builder` and `sync.Mutex` |

A field that holds a reader as an interface or a pointer is rejected too.

## Effect on the benchmarks

The [32-module benchmark](../../module-coverage.md) rises by two functions, from 1011 to 1013
1013 of 5,476. In most of its functions of this kind the field is a mutex, or the same function also calls a method on a struct in a slice.

The [rules benchmark](../../rule-coverage.md) gains eight rules about a till that holds a cash drawer, and about a type that reads codes through a `bytes.Reader` in a field. Six are proved, and `vergo try` finds an input that breaks the seventh, which is false on purpose. The eighth compares a shift with a multiplication and stays unproved. That makes 138 of 148.

## Checks

The oracle compares 408 compiled Go calls per architecture with fresh and JSON-restored evaluation, then with executable and interpreted Lean, including the struct that each call leaves. They cover empty data, positions after the end, and counts below zero. Four more calls cover a nil outer pointer. Eleven Go functions outside the model are rejected. Each target has a source challenge that the frozen contract rejects.

With Lean 4.22.0 and Go 1.26.12 or 1.27.5 on PATH, run

```sh
go test -count=1 ./internal/core -run 'TestStructPart'
go test -count=1 ./cmd/vergo -run 'TestConformance/m97|TestStructPartRules'
```
