# Milestone 35 — Slice ownership and aliasing
Historical, not current behavior.

[Go probes](../../../testdata/conformance/m35_alias/probes.go) · [Contracts and proofs](../../../testdata/conformance/m35_alias/verify/) · [Challenges](../../../testdata/conformance/m35_alias/suite.yaml)

## What does an earlier window see?

Slide allocates one extra cell, fills the prefix from the input, then copies the entire buffer into its suffix starting at index one. The destination is one cell shorter. The proof uses the returned count as the high bound on a previously saved suffix. For every input whose length plus one fits the target int, that window contains the entire original input, has the same length as the input and has no spare cells. This includes a zero count. A forward element-by-element overwrite would duplicate the first element.

Watch starts with four zero cells. It saves the window covering indices one and two and appends through a different window with low index one, length one and capacity two. The last allocation cell is accessible through the saved window's spare capacity. The three-index bound keeps it outside the append destination.

| Appended length | Storage used | Saved data | Saved spare |
|---|---|---|---|
| Zero | Original | [0, 0] | [0] |
| One | Original | [0, first input] | [0] |
| Two or more | New allocation | [0, 0] | [0] |

The theorem covers every growth policy and every input with representable resulting length. Both results have private origin and offset one.

## Model boundary

The [version 5 lowering](../../../internal/core/storage.go) extends [milestone 17](milestone-17.md). Each copy snapshots its source and computes the shorter length. The updated private root supplies the contents of each live window at its prior offset, length and capacity. This also works for nested windows and repeated copies. Scalar reads retain their original values.

Append retains the destination offset on reuse and starts at zero after growth. An observer references the checked append and its exact destination. When the result length fits the destination capacity the observer sees the result written back at the destination offset. Otherwise it sees the original root. Validation checks that each refreshed window came from the preceding root and that the append guard dominates the observation.

The [storage continuation](../merged/consolidation.md#storage-helpers-and-saved-slice-windows) also handles indexed stores and writes after append. Split appends through a one-cell prefix of a four-cell root, then copies into the result. The saved root sees those writes for up to three appended cells. With four, the result has grown and the old root remains zero. Borrowed writes, carrying live subwindows across loop edges and escaping addresses remain unsupported.

## Replay

Use Go 1.26.12 and Lean 4.22.0 on a host with linux/386 execution.

```sh
go test -count=1 ./internal/core -run 'TestStorage|TestControlAgreementMutants/lost_append'
go test -count=1 ./cmd/vergo -run 'TestConformance/m35'
```

The oracle compares 24 native observations per width against fresh and JSON-restored evaluation and both Lean traversals. Native checks compare contents through capacity and test disjointness from inputs by address. The private offset is supplied from the source bounds because the allocation base is local. Additional tests exercise nested repeated writes, shorter sources, missing guards and forged provenance. Source challenges change the count-based slice and widen the append capacity. An executable-only mutation hides the write from the observer and breaks agreement.
