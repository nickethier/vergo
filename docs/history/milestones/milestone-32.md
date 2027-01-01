# Milestone 32 — Integer arrays and writable slices
Historical, not current behavior.

[Roadmap](../../roadmap.md) · [Probes](../../../testdata/conformance/m32_collections/probes.go) · [Contracts and proofs](../../../testdata/conformance/m32_collections/verify/) · [Differential test](../../../internal/core/typed_writer_test.go)

For an input containing 3 and 7, replacing position zero with −1 in a copy of a named array returns the original pair and a second pair containing −1 and 7. Assigning a named slice to a local variable and writing through it changes what a read through the original slice sees. The function returns −1 and its modeled post-state contains −1 and 7. A negative index or an index equal to the length panics before either update.

## Representation and scope

The Go type checker resolves aliases and checks assignment compatibility. The frontend retains array lengths and canonicalizes defined element types to signed or unsigned 8-, 16-, 32- and 64-bit integers, plus target-sized int, uint and uintptr. Indices are Go int. The evaluator checks every input element against its scalar domain, including sign extension for narrow signed values. The Lean interface records the element width, signedness and range. Arrays use vectors and slices use lists. Signed elements use Int and unsigned elements use BitVec, with the existing uint64 slice adapter retaining List Nat and optional results.

Array updates produce new values. For a straight-line writer the caller lends one exclusive slice as the first argument, followed by scalar arguments. SSA copies and representation-preserving changes of slice type refer to the same window. Each direct store creates a new version and subsequent loads use that version. The final version follows any ordinary scalar results. The evaluator keeps its input buffer unchanged. Validation checks the ordered history and requires bounds checks before writes. Later accesses must reuse checked indices, and a later operation that could panic is rejected because a failed result has no modeled post-state.

The new writer path is restricted to root functions. Writable loops and calls through a writable slice retain their earlier uint64 restrictions. Multiple writable windows, escaping views, nested collections and changes to capacity remain outside this extension. Lowering trusts Go type and SSA resolution, identification of direct addresses and the mapping from source operations to expression checks. Agreement checks the two Lean translations of validated IR.

## Verification

The Replace and Share contracts quantify over every signed sample, index and input collection on linux/386 and linux/amd64. The [source challenges](../../../testdata/conformance/m32_collections/suite.yaml) return the updated array twice or negate a slice write. A separate executable-only mutation writes zero while the quotation retains the requested value.

The differential test instantiates both probes with all eleven integer types. For each architecture it checks 88 native observations against fresh and JSON-restored evaluation and both Lean definitions. It includes both valid indices, −1 and the length. Other tests exercise alias conversion, byte wraparound, nil and empty slices, malformed signed elements, missing checks and stale memory histories.

Run with the [supported tools](../../testing-and-ci.md) and linux/386 execution available.

```sh
go test ./internal/core -count=1 -run 'Test(TypedWriter|IndexedAccess|DirectStoreBoundary|NamedSlice|ArrayValueBoundary|Collection|TypedSlice)|TestAgreementMutants/typed-write'
go test ./cmd/vergo -count=1 -run TestConformance/m32
```
