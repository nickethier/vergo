# Milestone 17 — Slice backing storage
Historical, not current behavior.

[Roadmap](../../roadmap.md) · [Conformance suite](../../../testdata/conformance/m17_storage/) · [Testing and CI](../../testing-and-ci.md)

The self-contained [Pgids.Merge fixture](../../../testdata/conformance/m17_storage/probes.go) consumes two sorted slices and appends the smaller head into a fresh allocation. Equal heads select the right input first. The [contract](../../../testdata/conformance/m17_storage/verify/Merge.lean) requires the combined length to fit a target int. For every pair of inputs it proves exact agreement with list merge, preservation of multiplicities, fresh ownership and no spare capacity. If both inputs are sorted the result is sorted. Neither input needs to be nonempty. With both empty, freshness denotes construction of an empty slice without writable storage. It makes no claim about the address of a zero-byte allocation.

The [proof](../../../testdata/conformance/m17_storage/verify/MergeProof.lean) tracks the unused capacity as the sum of the two remaining input lengths. Each transition consumes one element and one spare slot. Either empty-input branch appends the remainder in one step. The resulting theorem is independent of Go's append growth policy. The external bbolt repository remains unchanged.

## Calling convention and safety

Version 5 accepts slice arguments and one slice result with underlying uint64 elements, including named types and value receivers. The [SSA lowering](../../../internal/core/storage.go) uses a single live private allocation, immutable borrowed arguments, two- and three-index windows, len, cap, head reads, target-width wrapping int addition, signed int and unsigned uint64 comparisons, copy and variadic slice append. A single loop header can transfer borrowed windows and one owned accumulator simultaneously.

A [Lean window](../../../internal/core/Storage.lean) contains visible elements, the elements accessible by reslicing to capacity, a one-based input origin and a relative offset. Origin zero denotes private storage. The [Go evaluator](../../../internal/core/storage_eval.go) exposes these as the result slice including its capacity tail, Word and Fields[0].Word respectively. Borrowed inputs may overlap because contents through capacity remain stable. A write through a borrow is rejected, even if a particular append would grow. No partial private state escapes on failure.

Copy reads a snapshot and writes the shorter length, including when windows overlap. Append consumes the spare prefix or allocates with a zero-filled tail. The Lean growth parameter maps old capacity and required length to additional spare slots. Contracts quantify over this parameter. Native evaluation uses host append. Target observations should use the target runtime's surplus. Growth assumes a representable capacity and successful allocation. The model abstracts nil and empty inputs with the same capacity and contents.

Addition records an arithmetic site but never rejects execution. Negative results can participate in comparisons and further arithmetic. Allocation and slicing check the resulting lengths and bounds at the operation that uses them.

Storage writes retire earlier local views. Validation checks branch-local guards, operand types, copy destination provenance, ownership transfer and target bounds before execution or quotation. A failed check or exhausted budget returns none. The default visit budget is one plus total input length. The evaluator caps requested allocations and appended lengths at 2²⁴ elements for resource safety. It distinguishes exhausted fuel from invalid operations. Arbitrary heap graphs, live mutable aliases after writes, copy counts, element-list append, pointer escapes and calls remain outside this fragment.

## Replay

Run with Lean and linux/386 execution available.

```sh
go test -count=1 ./internal/core -run 'TestStorage|TestControlAgreementMutants/reversed_merge'
go test -count=1 ./cmd/vergo -run '^TestConformance$/^m17_storage$'
```

The native oracle compares 54 observations across the two widths with the evaluator, generated Lean and quoted interpreter. Shift exercises overlapping copy, Grow forces reallocation on nonempty inputs and Spare exposes the capacity tail. Source challenges reverse the merge comparison, borrow an input on an empty branch and reverse the overlapping copy. An executable-only comparison mutation separately tests translation agreement. A packet fixture checks an unrelated named slice, constant allocation, self-append and invalidation of old views.
