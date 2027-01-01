# Milestone 30 — Mutable loop state
Historical, not current behavior.

[Go probes](../../../testdata/conformance/m30_mutable/probes.go) · [Contracts and proofs](../../../testdata/conformance/m30_mutable/verify/) · [Conformance suite](../../../testdata/conformance/m30_mutable/suite.yaml)

## What survives a panic?

Call `Advance(&a, nil, 3)` with `a.N = 7`. Two visits increment the first cell. On the third visit, the function tries to increment the second cell and panics. The caller observes 9. With only two visits available, verification reports exhaustion and makes no claim about the final memory.

The [original Cycle example](../../../testdata/conformance/m24_composition/rejected.go) now passes discovery. Its duplicate in this suite lets the mutation tests change the key without editing milestone 24.

## Quantified results

The contracts cover every uint8 counter, natural fuel budget and modeled memory input on linux/386 and linux/amd64. Payload increments wrap modulo 2⁶⁴.

| Function | Property |
|---|---|
| Cycle | Repeat an increment on the true key, reading zero when absent. Preserve the false key and reflect writes through an aliased observer. A nil map panics on the first write. |
| Advance | Increment the first cell until one visit remains. Increment the second and return immediately. An alias observes all increments. A nil dereference preserves the writes through the live cell. |
| Bump | Add the trip count to the first element and preserve the tail. A positive count on an empty window panics before a store. |

Cycle and Bump use n + 1 visits on success, including the final exit test. Advance uses n visits for a successful positive count. Every zero-trip case still costs one visit.

## Model and limits

A [single natural header](../../../internal/core/mutable_loop.go) separates entry from repeated execution. The next edge evaluates all incoming scalar values and snapshots simultaneously. Entry and step dispatch on the same immutable identities. Equal nonzero identities use the first snapshot, and nil inputs keep their placeholders. The validator checks the dispatch tree and rejects reads of stale entry snapshots in a step. Record and Boolean-key map loops use wire tags 30 and 31 respectively.

A writable uint64 slice with a non-int scalar parameter and a single header can use the explicit-fuel interface. The window travels in the last slot. Validation follows each path from the current window through the stores to the exit. A bounds failure returns the window used by the faulting access. This path excludes calls and other partial operations. Existing all-int sorting adapters retain their original interfaces.

A pointer loop can call a [straight-line writer](milestone-28.md). The caller records both snapshots at entry and at each step. If the writer updates the first cell and then faults on the second, the panic exposes the updated cell. The [integration tests](../../../internal/core/mutable_loop_test.go) cover this failure, a shared cell, and a guarded scalar helper call.

The caller excludes concurrent access and lends the slice exclusively. The new pair path excludes map-valued joins, iteration, multiple headers and scalar helpers that may panic. SSA extraction, alias classification and lowering remain trusted. Agreement checks the executable renderer against the independent quotation for every budget.

## Evidence and replay

The [native test](../../../testdata/conformance/m30_mutable/native_test.go) produces 36 observations per architecture. The [oracle](../../../internal/core/mutable_loop_test.go) compares fresh and JSON-restored IR and both Lean traversals at the required budget and one visit short. Additional probes exercise a late bounds failure and a nil map write after earlier updates. Source mutations change the key, exit condition and increment. An executable-only renderer mutation returns the original cell after a panic and breaks agreement.

Use Go 1.26.12, Lean 4.22.0 and a host that runs linux/386 binaries.

```sh
go test -count=1 ./internal/core -run 'TestMutable|TestMapBranchComposition|TestControlAgreementMutants/lost_panic_state'
go test -count=1 ./cmd/vergo -run 'TestConformance/m30|TestConformance/m24/scan'
```
