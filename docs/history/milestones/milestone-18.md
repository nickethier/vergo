# Milestone 18 — Maps
Historical, not current behavior.

[Roadmap](../../roadmap.md) · [Go probes](../../../testdata/conformance/m18_maps/probes.go) · [Proofs](../../../testdata/conformance/m18_maps/verify/)

The [counter contract](../../../testdata/conformance/m18_maps/verify/Increment.lean) checks a Go increment for every Boolean key, starting map, alias and nil case. A second clause composes the translated operation over an arbitrary list of Boolean observations. [Induction](../../../testdata/conformance/m18_maps/verify/IncrementProof.lean) proves that each final count equals its initial count plus the number of occurrences of that key, modulo 2⁶⁴. The iteration over observations lives in Lean. The Go entry point processes one observation per call.

## Domain and results

Version 6 supports one or two leading maps with underlying Boolean keys and uint64 values, followed by scalar arguments. Both possible keys fit in one complete snapshot. Each has an independent presence bit and payload. A missing key reads as zero regardless of the unused payload. Updating a key sets its presence bit even when the new value wraps to zero. Deleting a key clears the bit and resets its payload. The other key retains both fields.

The [memory pair convention](milestone-16.md) supplies two opaque identities, two snapshots and the scalar arguments. With one map, the second slot represents a caller's observer. Pass zero and an empty snapshot to omit the observer. Equal live identities share the first snapshot. A successful result includes both final snapshots after the Go results. Nil slots retain their placeholders. Callers exclude concurrent access.

| Operation | Nil map | Missing key | Present zero |
| --- | --- | --- | --- |
| Observe | 0, false | 0, false | 0, true |
| Increment | panic | inserts 1 | stores 1 |
| Remove | no effect | remains absent | becomes absent |

Remove then looks up the same key through another reference. A shared reference sees the deletion and a distinct map keeps its original binding. [Milestone 26](milestone-26.md) adds failure snapshots so that Late preserves a visible mutation when a subsequent nil write panics.

## Translation boundary

[Lowering](../../../internal/core/maps.go) resolves SSA lookups, comma-ok extracts, map updates, uint64 addition and builtin delete in program order. Branches on keys and presence bits select immutable record fields. The frontend limits expansion to 1024 instruction visits across the identity partitions. Validation checks the snapshot schema, identity partition, alias equality and preservation of nil slots. The ordinary record evaluator, Lean renderer and quoted interpreter handle the resulting tree.

The original subset accepts straight-line entry points. [Milestone 24](milestone-24.md) adds acyclic branches and total scalar helpers. Allocation, escapes, general calls and loops are outside it. A map range receives an explicit diagnostic because Go leaves iteration order unspecified. In particular, First cannot justify a deterministic choice of key. Code needing a fixed order can access false and true explicitly. A general range proof would need to cover every allowed order.

## Replay

With Lean and linux/386 execution available, run

```sh
go test -count=1 ./internal/core -run 'TestMaps|TestControlAgreementMutants/inverted_map'
go test -count=1 ./cmd/vergo -run '^TestConformance$/^m18_maps$'
```

The [oracle](../../../internal/core/maps_test.go) compares 120 native observations across linux/386 and linux/amd64 against IR evaluation and both Lean executions. A separate mutation flips the executable alias test while leaving the quoted IR unchanged. The suite challenges each frozen contract with a source change and a native distinguishing input.
