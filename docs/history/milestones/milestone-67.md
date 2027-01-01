# Milestone 67 — Methods that change a slice, a number or a string
Historical, not current behavior.

[Go functions](../../../testdata/conformance/m67_named/probes.go) · [Rejected functions](../../../testdata/conformance/m67_named/rejected.go) · [Contracts and proofs](../../../testdata/conformance/m67_named/verify/) · [Conformance suite](../../../testdata/conformance/m67_named/suite.yaml) · [Receivers](../../../internal/core/receiver_boundary.go) · [Differential test](../../../internal/core/named_writes_test.go)

Go code often gives a slice its own type, with methods that change it:

```go
type Tags []string

func (t *Tags) Add(tag string) {
	if t.Has(tag) {
		return
	}
	*t = append(*t, tag)
}
```

Vergo accepted a pointer receiver only when it pointed to a struct. It now also accepts one that points to a slice, a number, a bool or a string. A function or a [Go rule](../../rules.md) can call such methods on its own variables.

`Add` also calls a function with a loop before it writes. Vergo rejected that for every receiver, and now accepts it. A function can also call a method that has a loop itself, on its own struct or slice. A loop can fill such a slice, as in `for _, x := range xs { t.Add(x) }`, which builds on [Milestone 80](milestone-80.md).

## What the proofs establish

* **Tags.Add** puts a new tag at the end. A tag that is there already changes nothing.
* **Once** adds the same tag twice to an empty list, which then has one tag.
* **Stack.Pop** returns the last number and takes it off the stack. For an empty stack it returns false.

The contracts cover linux/386 and linux/amd64.

## How it works

The model of such a variable is a struct with one field, `Value`. So the rules for [methods that write](milestone-48.md) and for [structs in local variables](milestone-49.md) apply without a change. The validator still replays every store and call, and rejects a program that loses one.

The rules about shared memory of [Milestone 65](milestone-65.md) and [Milestone 76](milestone-76.md) apply too. An append in a method can write into the memory of the slice that the variable came from, and the caller may not use those elements afterwards.

A call to a method with a loop starts with as much fuel as its caller got, as described in [Milestone 70](milestone-70.md). If such a call panics, the model does not describe what the method had already written. The report says so.

## Remaining rejections

| Probe | Use |
|---|---|
| Codes.Put, Grid.Put | A pointer to a map or an array as the receiver |
| Stack.Fork | Two appends to the same slice |
| Delayed | An append to a slice that a loop kept from an earlier pass |
| Order | A read in the same expression as a call that changes the variable |
| Leak, Shared | A pointer to a slice as a result, or as an argument other than the receiver |

Later, [Milestone 95](milestone-95.md) added writes to an element, as in `(*s)[0] = x`.

A method that is called on a field, as in `c.tags.Add(tag)`, is not supported yet either.

## Effect on the benchmarks

On the [32-module benchmark](../../module-coverage.md), accepted functions rise by 43, from 775 to 818 of 5,476. Most of them are the flag types in `pflag`. Lean confirmed that the generated model agrees with the extracted code for all 43, on linux/386 and linux/amd64.

The [rules benchmark](../../rule-coverage.md) gains two rules. Vergo proves the one about a stack. It models the one about a list without duplicates, but does not prove it yet.

The 64 frozen models did not change.

## Checks

The oracle calls thirteen compiled Go functions that use such methods on their own variables. It compares them with the evaluator, before and after a JSON round trip, and with executable and interpreted Lean, on linux/386 and linux/amd64. Forged programs that lose a call or a store, or give back another state, fail validation. Each target has a source challenge that the frozen contract rejects.

With Lean 4.22.0 and Go 1.26.12 or 1.27.5 on PATH, run

```sh
go test -count=1 ./internal/core -run 'TestNamed'
go test -count=1 ./cmd/vergo -run 'TestConformance/m67'
```
