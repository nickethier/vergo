# Milestone 16 — Memory identity
Historical, not current behavior.

[Roadmap](../../roadmap.md) · [Conformance suite](../../../testdata/conformance/m16_memory/) · [Testing and CI](../../testing-and-ci.md)

Two pointers can have equal contents and still refer to different objects. The [Update fixture](../../../testdata/conformance/m16_memory/probes.go) exposes that distinction. It adds a delta through the first pointer, increments through the second and reads the first again. Starting from 5 with a delta of 3, the final read yields 8 for distinct objects and 9 for a shared object. The [proof](../../../testdata/conformance/m16_memory/verify/Update.lean) covers every delta, including wraparound, and preserves both tags.

## Calling convention

Version 4 accepts two leading pointers to the same nonzero-sized named record. A method receiver counts as the first pointer. Named nested records and scalar leaves use the existing snapshot representation. Scalar parameters and scalar results keep their ordinary Go order.

The first two model inputs are opaque target-width identity tokens. Zero denotes nil. The next two inputs supply initial snapshots, followed by the ordinary scalar parameters. Only nilness and identity equality are observable. The model returns the ordinary Go results followed by two final snapshots in pointer order. Callers exclude concurrent access.

| Identities | Initial state | Successful return |
| --- | --- | --- |
| Both zero | No live object | Both placeholders unchanged |
| First zero | Only second live | First placeholder unchanged |
| Second zero | Only first live | Second placeholder unchanged |
| Equal and nonzero | First snapshot supplies the shared object | Both outputs show the same final value |
| Distinct and nonzero | Two independent snapshots | Each output shows its own final value |

Passing nil is legal. A dereference on the executed path panics. The [Meta.Copy contract](../../../testdata/conformance/m16_memory/verify/Copy.lean) states the distinct-object, self-copy, nil-source and nil-destination cases separately. The proof checks a self-contained nested record with the Go body `*dst = *m`. The external bbolt corpus is unchanged.

## Translation and validation

[Lowering](../../../internal/core/memory.go) specializes the existing SSA walker for the five rows above. Each row maps a pointer to a canonical storage binding or nil. Loads capture the value at that instruction. Stores replace the current binding, so subsequent reads through aliases see the update. The generated branch tree uses the existing evaluator, Lean renderer and independently quoted interpreter.

Validation checks the dispatch predicates, record schemas, input and output order and per-path use of live snapshots. It rejects computations on identity tokens, reads from unused snapshots, changes to nil placeholders and divergent alias results. The rendering evidence records the domain and both post-states. Existing single-receiver methods retain their calling conventions.

[Milestone 24](milestone-24.md) adds total scalar helper calls over values read from snapshots. Pointer phis, escapes, calls passing pointers, general heap allocation, zero-sized objects, loops and references inside records are outside this model. The compiler rejects potential nil dereferences after a visible store, since the panic outcome cannot carry partial state. This keeps the two late-access fixtures from Milestone 12 blocked at the offending operation. Checking both pointers before writing allows Update to write through both.

## Replay

Run from the repository root with Lean on PATH and linux/386 execution available.

```sh
go test -count=1 ./internal/core -run 'TestMemory|TestControlAgreementMutants/inverted_pointer'
go test -count=1 ./cmd/vergo -run '^TestConformance$/^m16_memory$|TestMemoryPairEvidence|TestAuthorMethods'
```

The suite proves four targets on linux/386 and linux/amd64. It challenges copy direction, a missing nil panic, a skipped aliased write and a comparison of contents in place of identity. The [native oracle](../../../internal/core/memory_test.go) compares 96 observations across both architectures with IR and both Lean executions. A separate executable-only mutation inverts the identity test and must break translation agreement.
