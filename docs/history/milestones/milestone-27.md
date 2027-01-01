# Milestone 27 — Read-only memory across calls
Historical, not current behavior.

[Roadmap](../../roadmap.md) · [Function effects](milestone-25.md) · [Examples](../../../testdata/conformance/m27_readers/probes.go) · [Proofs](../../../testdata/conformance/m27_readers/verify/)

A read through an alias must see every write that precedes the call. A value returned by an earlier call must survive later writes. The caller owns the memory and resolves identity at each call site. A direct reader takes the current snapshot or stable slice as its first input, optional scalars after it and returns a scalar.

## What crosses the boundary

| Example | Input to the helper | Contract |
|---|---|---|
| Observe | A non-nil record selected by the caller's alias partition | After an optional wrapping increment of the first cell, return the second cell's current value. Either nil pointer yields zero before any store. |
| Inspect | A Boolean-key map snapshot including presence bits | An enabled write sets the chosen key to seven. An observer sees that write exactly when the maps alias. A nil observer reads zero. Writing to a nil destination panics. |
| Sized | The typed loop's stable byte slice | Add the slice length to the seed twice modulo 2⁶⁴. Three header visits suffice regardless of the length. |

The frontend reuses field-load lowering for pointer readers and the existing map decision tree for lookup and comma-ok. A nil map enters a reader as an empty map because the admitted operations cannot distinguish them. Inactive caller snapshots stay untouched. The ordinary value call retains the helper body, ordered call site and independent executable and quoted Lean definitions.

Validation recomputes the effect summary after deserialization. Readers must be acyclic leaves with no writes, allocation or possible faults. The rendering receipt checks the helper's input domain against the caller's snapshot or slice, including element and field types. Scalar-only helper trees retain their [Milestone 24](milestone-24.md) rules.

## Limits and trust

The caller must establish pointer non-nilness before the call. Snapshot readers cannot compare identities, capture references, forward them or mutate them. The existing map key and value restrictions apply. The slice rule admits total operations such as length. Indexed loads requiring a bounds check remained outside this rule until [Milestone 77](milestone-77.md). Fallible calls after a visible store require a representation of the post-panic state.

SSA extraction, path selection and conversion of borrowed inputs to snapshots remain trusted. The [differential oracle](../../../internal/core/composition_oracle_test.go) checks 34 native observations per architecture against fresh and restored IR and both Lean paths. A renderer mutation changes a reader while holding its quotation fixed. Separate [source challenges](../../../testdata/conformance/m27_readers/suite.yaml) alter the observed pointer, lookup key and slice length under the original contracts.

## Replay

With the [supported tools](../../testing-and-ci.md) and linux/386 execution available, run

```sh
go test -count=1 ./internal/core -run 'TestReader|TestCompositionOracle|TestComposedHelperBoundary'
go test -count=1 ./cmd/vergo -run 'TestCompositionReceipt|TestConformance/m27'
```
