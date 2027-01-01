# Milestone 26 — Memory on failure
Historical, not current behavior.

[Roadmap](../../roadmap.md) · [Go probes](../../../testdata/conformance/m26_failure/probes.go) · [Lean contracts and proofs](../../../testdata/conformance/m26_failure/verify/) · [Source mutations](../../../testdata/conformance/m26_failure/suite.yaml)

## What survives a panic?

Start with an empty map m. Risky stores 1 at the true key and calls a helper that divides the stored value by d. When d is zero, a caller that recovers can still read 1. LateWrite increments that key and then stores zero in a second map. If the second map is nil, the increment survives. Reversing the stores leaves the key absent.

| Case | Observation |
|---|---|
| Risky with nil m | The first write panics before division. Both placeholders or prior views survive. |
| Risky with non-nil m | The entry is present with value 1 on either exit. An aliased observer sees it. |
| LateWrite with a false key | Both maps keep their initial contents. |
| LateWrite with a true key and nil m | The first write panics. The other map stays unchanged. |
| LateWrite with a true key and only the second map nil | The increment wraps modulo 2⁶⁴ and the key becomes present before panic. |
| LateWrite with two live maps and a true key | Distinct maps show the increment and a stored zero. Aliases both show a stored zero. |

## Implementation and trust boundary

The paired-memory IR selects FailureState for a fallible scalar helper or a possible nil write after a committed update. Each check carries its own pre-check pair in OnFailure. A panic terminator carries the pair in Values. Branches fork immutable views. A nil identity preserves its input placeholder and equal live identities share the first snapshot. Validation checks types, alias consistency and availability of earlier operations before each check. In particular a failed call cannot supply its own result to the failure state.

Execute returns the panic cause and detached snapshots in PostState. Eval keeps the historical error interface. Lean's MemoryOutcome carries either the ordinary return tuple with final snapshots or just the panic snapshots. The Lean contract distinguishes success from panic without encoding the runtime panic message. The executable continuation and quoted interpreter independently render their failure expressions. The proof receipt records the memory-outcome adapter and transitive helper effects.

The acyclic frontend covers Boolean-key maps with uint16 or uint64 values. Helpers with possible faults must have a scalar-only call graph with one scalar result per function. Iteration, escaping maps and writable map arguments to helpers remain outside this increment. Existing models with no partial writes keep their previous interfaces. This work assumes stable caller memory and trusts SSA extraction and the selection of snapshots at each source operation.

## Replay

The [native oracle](../../../testdata/conformance/m26_failure/native_test.go) recovers panics and records 40 observations per architecture. The [comparison tests](../../../internal/core/maps_test.go) replay fresh and JSON-restored IR and check both Lean definitions. A separate probe distinguishes two failing call sites, including an unused result. A renderer mutation erases one committed store while keeping the quotation fixed. The source challenges alter the stored value and reverse the writes. Both contracts quantify over the full modeled input domain on linux/386 and linux/amd64.

Run with the [supported toolchains](../../testing-and-ci.md) and Lean on PATH.

```sh
go test -count=1 ./internal/core -run 'TestFailure|TestMaps|TestMapBranchComposition|TestComposedHelperBoundary'
go test -count=1 ./cmd/vergo -run 'TestCompositionReceipt|TestConformance/m(24|26)'
```
