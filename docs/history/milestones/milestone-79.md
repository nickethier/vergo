# Milestone 79 — Maps in struct fields
Historical, not current behavior.

[Go functions](../../../testdata/conformance/m79_map_fields/probes.go) · [Rejected functions](../../../testdata/conformance/m79_map_fields/rejected.go) · [Contracts and proofs](../../../testdata/conformance/m79_map_fields/verify/) · [Conformance suite](../../../testdata/conformance/m79_map_fields/suite.yaml) · [Lowering](../../../internal/core/map_fields.go) · [Differential test](../../../internal/core/map_fields_test.go)

A configuration struct often holds a map, as in `c.Labels["env"]`. [Milestone 51](milestone-51.md) let code use such a struct only if it never read the map. Now functions, methods and [Go rules](../../rules.md) can read it, build a struct with a map, and pass and return such a struct.

## What the proofs establish

* **Allows** refuses a number exactly if the map has a hard limit below it.
* **Rename** writes another field unless a label forbids it, and leaves both maps alone.
* **NewDev** builds a struct with a map literal whose second key can equal the first. The later entry wins, as in Go.

The contracts cover linux/386 and linux/amd64.

## The model

A map field is a list of pairs, like a [map argument](milestone-66.md), and the lookups are the same. Keys can be numbers, Booleans and strings. Elements can be those or structs of them. Nil and empty are the same list, so `c.Labels == nil` is rejected.

Vergo first tries the older model, which leaves the field out. It uses the new one only if the code needs the map. So earlier contracts keep their Lean structure, and a cache with a map that no method reads stays simple.

## Why this is sound

Go copies a struct without copying its maps, so two structs can share one. The list in the model is a copy. The two agree as long as nothing writes to the map after a struct holds it, and Vergo rejects every way to do that:

* A write or `delete` on a map field, on a map argument or on any other map that the function did not make.
* A write to a local map that can come after a struct got the map, also in a loop, and also if a call returned the struct.

The code can also follow a pointer to such a struct, as in `if c != nil { return c.Labels["env"] }`. This combines the field with the model of [pointers that may be nil](milestone-73.md), where nothing may be written through a pointer. Vergo tries that only if the simpler models fail.

A loop can pass a struct with a map to a function on every visit, as **AnyDev** does.

Whether two structs share a map cannot be seen by reading alone, because Go compares maps only with nil. The report states that the model does not show it, and that nothing may change the map during the call. The validator checks the types of these fields again. An element can only be a struct of plain values, so no struct can contain itself through a map.

A local map can have a size hint that is not constant, as in `make(map[string]int64, n)`. Go ignores a negative hint for a map, so this cannot panic. As elsewhere, the model assumes that allocation succeeds.

## Remaining rejections

| Probe | Why |
|---|---|
| Config.Label, Config.Unlabel | A write to a map that the struct holds |
| Stamp, LabelInList | A write to a map behind a pointer, or in an element of a slice |
| Later, LaterInCall, LaterInLoop, LaterByPointer, LaterInList | A write to a local map that a struct can hold |
| IsNil | A comparison with nil |
| Total | A loop over a map in a field |
| Tree.Leaf, Lists.Has | An element that contains a map or a slice |

A method that writes to its receiver cannot take a map argument. [Milestone 99](milestone-99.md) later lifted this. A rule that links a loop to a lookup inside the function that it calls can stay unproved.

## Effect on the benchmarks

The [rules benchmark](../../rule-coverage.md) gains five rules about a deployment with labels, and Vergo proves all five. On the [32-module benchmark](../../module-coverage.md), accepted functions rise by 4 of 5,476. Structs with maps in library code mostly fill them.

This also accepts 15 functions that earlier milestones rejected, in the suites of Milestones [49](milestone-49.md), [51](milestone-51.md), [61](milestone-61.md), [66](milestone-66.md), [69](milestone-69.md) and [73](milestone-73.md). One of them has no map field: a function can now use a local map next to a local struct with pointer methods.

## Checks

The oracle compares 261 compiled Go observations per architecture with fresh and JSON-restored evaluation, then with executable and interpreted Lean. Every map input has an extra entry with a repeated key, which must not count. A separate test runs the rejected functions and sees the struct change. Forged IR with other field types fails validation. Each target has a source challenge that the frozen contract rejects, and a [test](../../../cmd/vergo/prove_test.go) proves eight Go rules and finds three false ones.

With Lean 4.22.0 and Go 1.26.12 or 1.27.5 on PATH, run

```sh
go test -count=1 ./internal/core -run 'TestMapField'
go test -count=1 ./cmd/vergo -run 'TestConformance/m79|TestVerifyMapFieldRules'
```
