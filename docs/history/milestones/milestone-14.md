# Milestone 14 — Typed collections
Historical, not current behavior.

[Roadmap](../../roadmap.md) · [Conformance suite](../../../testdata/conformance/m14_typed_collections/) · [Testing and CI](../../testing-and-ci.md)

Vergo checks the six unsigned integer readers in Go's `encoding/binary` package. For example, [Big32](../../../stdlib/encoding/binary/Big32.lean) specifies the result by concatenating the first four bytes in order. The reader can ignore any suffix. With fewer than four bytes it must panic, even when the missing bytes would all have been zero.

The [shared proof](../../../stdlib/encoding/binary/Proof.lean) splits on the available prefix, discharges the bounds checks and connects concatenation to the shifts and bitwise ORs in Go. [The live checks](../../../cmd/vergo/binary_test.go) load the concrete littleEndian and bigEndian methods from the selected Go installation. They cover Uint16, Uint32 and Uint64 on linux/386 and linux/amd64. Dispatch through the ByteOrder interface stays outside the proof.

## Collection semantics

| Go input | Lean representation | Behavior |
| --- | --- | --- |
| Read-only slice of uint8, uint16, uint32 or uint64 | List of fixed-width bit vectors | Read the visible window with stable contents. |
| Fixed array of the same elements | Vector of fixed-width bit vectors with exact length | Pass and return by value. Updating a local copy preserves its source. |

The [type parser](../../../internal/core/collection.go) canonicalizes byte as uint8 at the IR boundary and distinguishes a zero-length array from a slice. The frontend accepts named collections with supported underlying types. Array length is bounded by the IR size limit.

[Indexed access](../../../internal/core/indexed_access.go) checks the signed int index when Go forms the address. Loads observe the current version of the local array. A store creates a new value. This preserves earlier reads during parallel assignment. The validator checks element types and path-local bounds evidence again when loading serialized IR. The evaluator checks lengths and element ranges, and returns independent array values.

New typed models expose bounds failures as panic outcomes. Existing uint64 slice profiles retain their calling conventions and exclusive-write rules. Narrow slice writes, escaping references, general slice construction, nested collections and array state carried across loop iterations remain outside this milestone.

## Replay

Run these commands from the repository root with Lean on PATH.

```sh
go test -count=1 ./internal/core -run 'TestCollection|TestIndexedAccess|TestArrayValue|TestTypedSlice'
go test -count=1 ./cmd/vergo -run '^TestConformance$/^m14_typed_collections$'
go test -count=1 -tags=stdlib ./cmd/vergo -run '^TestStdlibBinaryProofs$'
```

The [oracle](../../../internal/core/collection_oracle_test.go) compares native Go, the IR evaluator and both Lean execution paths on both architectures. Running the native tests requires 386 execution support. The self-contained suite tracks nine scan candidates and three blockers, proves six targets on both widths and challenges the proofs with offset, truncation, byte order, copy and short-input defects. Live standard-library proofs run separately under the stdlib tag.
