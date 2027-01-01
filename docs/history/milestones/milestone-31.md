# Milestone 31 — Nested value records and receiver updates
Historical, not current behavior.

[Roadmap](../../roadmap.md) · [Receiver mutation](milestone-12.md) · [Go examples](../../../testdata/conformance/m31_records/probes.go) · [Contracts](../../../testdata/conformance/m31_records/verify/)

A meter embeds counters, which in turn embed a pair of 64-bit values. Calling `Tick(true)` with count 7 and backup 11 returns 11 and leaves count 8 and backup 7. It copies the counters before incrementing the promoted field, then reads the old count through that copy. Disabled calls leave every field unchanged.

## How field paths work

Ordinary value records already support nested construction, projection and copying. Receiver methods now use the same immutable expressions. Go resolves promoted selectors before extraction, so `m.Count` and `m.Counters.Pair.Count` produce the same sequence of field indices. A load keeps its value at the instant it executes. An update rebuilds the affected ancestors while preserving untouched siblings. A local record copy can be changed independently and assigned back as a whole. An explicit Go conversion between differently named records still requires matching field layouts in the shared lowering code.

The store log retains its existing top-level field and carries an optional sequence of child indices. Validation independently reconstructs each branch's final receiver from these stores, checking indices, blank fields, types, work limits and snapshots. Existing direct setters retain their encoding. Computed subrecord replacements use the branch-local log. Both Lean translations and the evaluator consume ordinary record expressions.

## Scope and trust

Receivers must be non-nil and writable receivers require exclusive access. Each nested record must be a named package-level value with supported scalar leaves. Embedded pointers, hidden references, address comparisons and escaping field addresses remain unsupported. Promoted method calls, pointer aliases and loops are outside this increment. The compiler's field resolution, SSA extraction and address-use analysis remain trusted.

## Verification

The Read and Tick contracts cover every receiver snapshot, including wraparound. Tick checks the explicit result and the complete post-state for both flags. The source challenge replaces the saved count with the incremented count. A separate mutation changes the executable return projection while keeping the quotation fixed.

The [differential test](../../../internal/core/composite_receiver_test.go) compares eight native cases per architecture against fresh and JSON-restored IR plus both Lean definitions. It also tries corrupt store paths, including a sibling of the correct type. With [the supported tools](../../testing-and-ci.md) installed, run

```sh
go test ./internal/core -count=1 -run 'TestMeterReceiver|TestNestedReceiver|TestReadOnlyReceiver|TestReceiverReplay'
go test ./cmd/vergo -count=1 -run TestConformance/m31
```
