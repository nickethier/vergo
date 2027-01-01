# Milestone 61 — Constructors of structs with maps, locks and callbacks
Historical, not current behavior.

[Go functions](../../../testdata/conformance/m61_cache/probes.go) · [Contracts and proofs](../../../testdata/conformance/m61_cache/verify/) · [Conformance suite](../../../testdata/conformance/m61_cache/suite.yaml) · [Differential test](../../../internal/core/skipped_stores_test.go)

[Milestone 51](milestone-51.md) let functions and [Go rules](../../rules.md) use a struct with fields that Vergo cannot model, but only if no code set those fields. So Vergo rejected the usual constructor of such a struct, as in `return &Cache{max: max, items: map[string]int64{}}`. Now a function can set those fields in a struct that it made, and return a pointer to it.

## What the proofs establish

* **New** sets a map, a callback, a channel, an interface, a pointer and a nested struct with a map of its own. The contract covers the other fields.
* **Open** sets the fields one by one, or returns nil with an error.
* **Fits** is a rule about a cache that `Open` made. It holds for every size and both amounts.
* **Reset** gives a cache a second map. That does not change what the cache holds.

The contracts cover linux/386 and linux/amd64.

## Why this is sound

The model leaves these fields out, and still no code that Vergo accepts can read one. So the only question is whether setting the field can do something else that the model would miss. Vergo accepts the store only if it cannot:

* The struct is in one of the function's own variables, or is the new struct that a constructor returned. Setting a field through a pointer that could be nil can panic, so [the check on the error](milestone-59.md) applies to these stores too.
* The value is a constant, a function that captures nothing, or a new map, channel or variable. An interface can hold any of these.
* Nothing else in the function uses that value. If the code also puts something in the map, or gives it to a second struct, Vergo rejects it.
* The size of a new map or channel is a constant of at most 65,536, because a bad size panics.

Such a struct can leave a function only through a pointer to a new struct. The report then lists the fields that the model leaves out, so a reader can see that the contract says nothing about them. The validator checks this again on the IR.

## Model boundary

These stay outside:

* a map or slice that the constructor fills, or that comes from an argument or another function (for a map, partly lifted by [Milestone 79](milestone-79.md) and [Milestone 99](milestone-99.md))
* a callback that captures a variable
* a method that sets such a field, as in `func (c *Cache) Clear() { c.items = nil }` (lifted by [Milestone 79](milestone-79.md))
* returning such a struct by value

The [32-module benchmark](../../module-coverage.md) rises from 445 to 460 accepted functions of 5,476. All 15 are constructors, such as `mux.NewRouter`, `httprouter.New` and `backoff.NewExponentialBackOff`. The [rules benchmark](../../rule-coverage.md) rises from 22 to 23 settled rules of 24.

## Checks

The oracle compares 315 compiled Go observations per architecture with fresh and JSON-restored evaluation, then with executable and interpreted Lean. Nineteen Go functions that read such a field, share its value or set it elsewhere are rejected. Forged IR that returns such a struct without declaring it as new fails validation. Each target has a source challenge that the frozen contract rejects. Lean accepts the generated agreement proof for 11 of the 15 new benchmark functions. The other four were not tried.

With Lean 4.22.0 and Go 1.26.12 or 1.27.5 on PATH, run

```sh
go test -count=1 ./internal/core -run 'TestSkippedStore'
go test -count=1 ./cmd/vergo -run 'TestConformance/m61'
```
