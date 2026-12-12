# Milestone 4 proof experiments

## Duplicate branch of pdqsortOrdered

[PartitionCaller.lean](PartitionCaller.lean) applies the checked partition summary to the interpreted program under a predecessor bound and the caller's comparison guard. Run `go test -count=1 ./cmd/vergo -run '^TestPartitionCaller$'` with Lean on PATH to check both widths. The [experiment](../../cmd/vergo/partition_caller_test.go) imports the generated proof project and replaces the final audit with the downstream theorem. The caller's control flow and the origin of the predecessor bound remain open.

## Insertion sort proof experiment

The [standalone Lean model](Insertion.lean) proves that insertion sort on a valid half-open interval finishes, orders all in-range pairs, preserves multiplicities and leaves every exterior index unchanged. It uses natural indices and values. This handwritten prototype shares lemmas with the [source-derived proof](../../examples/slices/InsertionSort.proof). Only the source-derived proof counts toward the standard-library matrix.

Run the axiom audit and the earlier private-helper frame experiment from the repository root.

```sh
go test -count=1 ./internal/core -run '^TestInsertionPrototype$'
python3 research/m4/frame_probe.py
```

## Mapping to Go 1.26.12

The installed `slices.insertionSortOrdered` has eight SSA blocks under the pinned x/tools version. Block numbers below describe that extraction only. Recognize back edges and incoming phi operands using dominance and predecessor identity.

| Blocks | Operation | Transition |
|---|---|---|
| 0 | Compute `a+1` | Start outer loop with original memory |
| 1, 2, 3 | Outer phi for i and test `i < b` | Enter inner loop with j = i or return current memory |
| 4, 7 | Inner phi for j, then short-circuit `j > a && cmp.Less(data[j], data[j-1])` | Load operands only on the true edge of the bounds test |
| 5 | Read both elements, swap and decrement | Return to inner header with new memory, unchanged i and j−1 |
| 6 | Increment outer index | Return to outer header with the inner loop’s final memory |

The [loader](../../internal/core/nested_loops.go) carries the header selector, both indices and the updated memory in typed slots. The [integration report](../../docs/mutation.md#insertion-sort-from-nested-ssa) describes the proof and regression tests.

## Proof ingredients

- [InsertionStep.lean](../../internal/contracts/InsertionStep.lean) tracks a sorted prefix with the moving key removed. All entries to its right are at least the key. A strict adjacent inversion preserves that invariant after a swap. Stopping proves sortedness of the extended prefix.
- [InsertionFuel.lean](../../internal/contracts/InsertionFuel.lean) charges one visit per executed header, including the failed final outer test. With width n, each outer iteration has room for at most n inner visits. The measure decreases on entry, shift and advance. The initial bound is (n + 1)².
- [Insertion.lean](Insertion.lean) combines the measure and invariants by induction on fuel. The [audit](../../internal/core/insertion_prototype_test.go) checks the combined theorem in a downstream module.

The source proof requires the initial `a+1` to fit the signed machine width because Go evaluates it before testing the interval. The mathematical fuel calculation belongs to the verifier.

## Ordinary partition contract probe

Run `python3 research/m4/partition_probe.py` using Go 1.26.12. The [probe](partition_probe.py) exposes the installed private `slices.partitionOrdered` through a temporary overlay. It enumerates every nonempty window and pivot on lists of length up to six over zero, one and the maximum uint64. The 51,258 native executions informed the following properties, now checked in Lean.

- The pivot ends at `mid = lo + count(x < pivot)` with only strictly smaller values before it and only greater-or-equal values after it inside the window. This gives the predecessor bound for the right subrange. Both subranges exclude the pivot and shrink.
- The window preserves multiplicities and the prefix and suffix stay unchanged.
- Swap the pivot with the first element of the window in a copy. The flag is true exactly when the rest of this window already has all smaller values before all greater-or-equal values. When true, swapping the first element of that copy with position `mid` produces the exact output.

The flag was true in 40,630 cases. Of these, 16,847 changed the slice. For example, choosing index 0 on `[1,0]` returns index 1 and true with output `[0,1]`. Treating the flag as evidence of unchanged contents would be unsound.

The SSA for this toolchain has four headers. The first pair scans left and then right, with one signed phi each. A crossing returns immediately. Otherwise a swap transfers control to the nested pair with two outer phis and one inner phi, the shape used by equal-pivot partitioning. The [source-derived proof](../../examples/slices/Partition.proof) checks the partition and flag properties. A [downstream theorem](OrdinaryCaller.lean) derives the exact rank, strict shrinkage and both predecessor bounds on the interpreted result. Replay it with `go test -count=1 ./cmd/vergo -run '^TestPartitionCaller$/ordinary'`.

## Next control-flow experiment

Go 1.26.12 emits four headers for `partialInsertionSortOrdered` as well. Their roles differ. An outer counter and position feed a forward scan. Two optional shifts each introduce a local cursor while preserving the counter and scan position. The current sequential-scan layout cannot represent this graph. Before adding another special case, compute the live values at each header, including phi operands on incoming edges. Test simultaneous transfer and rejection of missing live values on small fixtures, then replay both partitions and insertion sort. Keep the predecessor-bound [frame probe](frame_probe.py) as a negative control.

The native probe also places disjoint adjacent inversions three positions apart in an otherwise increasing window with predecessor 0. On Go 1.26.12 the fifth repair spends the last step. The helper returns false without checking whether that repair finished sorting.

| Width | Inversions | Returned | Contents changed | Sorted afterward |
|---:|---:|---|---|---|
| 49 | 1 | false | No | No |
| 50 | 4 | true | Yes | Yes |
| 50 | 5 | false | Yes | Yes |
| 50 | 6 | false | Yes | No |

The candidate contract should require that true implies sortedness. A caller seeing false must continue with the updated slice and retain the permutation, exterior and predecessor guarantees. These examples rule out both an unchanged-on-false contract and an equivalence between the flag and final sortedness.
