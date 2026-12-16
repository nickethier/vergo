# Milestone 28 — Writable record arguments

[Roadmap](roadmap.md) · [Transfer](../testdata/conformance/m28_writers/probes.go) · [Contract and proof](../testdata/conformance/m28_writers/verify/) · [Challenges](../testdata/conformance/m28_writers/suite.yaml)

The caller passes two account pointers and an amount to a helper, then reads the destination balance. The helper debits the source before loading and crediting the destination. With an amount of three, the following observations distinguish the order of operations.

| Source and destination | Return or fault | Final balances |
|---|---|---|
| Two accounts holding 7 and 12 | 15 | 4 and 15 |
| One account holding 7 | 7 | Both views show 7 |
| Source holding 7 and nil destination | Panic on the second access | 4 and the nil placeholder |
| Nil source and destination holding 12 | Panic before any write | Nil placeholder and 12 |

The Lean contract covers every identity pair, snapshot and amount. Balances wrap modulo 2⁶⁴. Equal nonzero identities share the first snapshot, including when the supplied second snapshot differs. The self-transfer proof uses cancellation of wrapping subtraction followed by addition.

## Call boundary and trust

The existing identity dispatch fixes nilness and aliasing before each call. For a straight-line writer, the first nil access is therefore known at extraction. The frontend specializes the helper to the instructions before that fault or through its return. It retains an ordered call to this total function of two current snapshots and the scalar arguments. Its tuple replaces the caller's live roots in argument order. A fault then exits the caller immediately with those snapshots using [M26](milestone-26.md). The original nil placeholders stay in the caller. For shared arguments only one canonical root is updated.

SSA extraction, partition selection, identification of the faulting instruction and connection of tuple projections to caller roots remain trusted. Validation checks the helper's typed interface and recomputed effects, call dominance and the caller's alias and nil invariants. Receipt replay checks both returned record domains. Translation agreement compares independent Lean traversals of this IR. The separate transfer proof checks the expected algorithm.

The new call rule admits direct, non-generic package functions with two caller-owned pointers to the same snapshot record, optional scalar parameters and no Go results. Writer bodies are straight-line leaves. Escapes, allocation, globals, forwarding pointers, branches, division, remainder and shifts in writers remain unsupported. This rule does not admit writable maps or slices. A caller can issue multiple calls and can use a fallible scalar helper between them.

## Replay

The [oracle](../internal/core/writer_test.go) compares 25 native observations per architecture with fresh and JSON-restored evaluation and both Lean definitions. It changes the executable debit while keeping the quotation fixed. Source challenges independently alter the debit and reverse the writes. The second challenge observes the source after recovery from a nil destination fault.

With [the supported toolchains](testing-and-ci.md), Lean on PATH and linux/386 execution available, run

```sh
go test -count=1 ./internal/core -run 'TestWriter|TestReaderBoundary|TestMemoryOracle|TestCompositionOracle'
go test -count=1 ./cmd/vergo -run 'TestCompositionReceipt|TestConformance/m28'
```
