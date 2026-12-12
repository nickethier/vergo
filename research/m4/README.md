# Insertion sort proof experiment

The [standalone Lean model](Insertion.lean) proves that insertion sort on a valid half-open interval finishes, orders all in-range pairs, preserves multiplicities and leaves every exterior index unchanged. It uses natural indices and values. This is a handwritten prototype. The standard-library proof matrix excludes it until the loader, quotation and agreement checks cover the actual Go helper.

Run the axiom audit and the earlier private-helper frame experiment from the repository root.

```sh
go test -count=1 ./internal/core -run '^TestInsertionPrototype$'
python3 research/m4/frame_probe.py
```

## Mapping to Go 1.26.12

The installed `slices.insertionSortOrdered` has eight SSA blocks under the pinned x/tools version. Block numbers below describe that extraction only. Recognize back edges and incoming phi operands using dominance and predecessor identity.

| Blocks | Operation | Proposed transition |
|---|---|---|
| 0 | Compute `a+1` | Start outer loop with original memory |
| 1, 2, 3 | Outer phi for i and test `i < b` | Enter inner loop with j = i or return current memory |
| 4, 7 | Inner phi for j, then short-circuit `j > a && cmp.Less(data[j], data[j-1])` | Load operands only on the true edge of the bounds test |
| 5 | Read both elements, swap and decrement | Return to inner header with new memory, unchanged i and j−1 |
| 6 | Increment outer index | Return to outer header with the inner loop’s final memory |

The existing loader rejects this function at the second header. The next implementation should represent the current header and its live state in the typed IR. Preserve direct calls to checked pure comparators while continuing to reject mutable callees. Test both inner exits, duplicates, an empty interval, and a descending input with nonzero offset. A broken lower bound must expose an exterior change.

## Proof ingredients

- [InsertionStep.lean](InsertionStep.lean) tracks a sorted prefix with the moving key removed. All entries to its right are at least the key. A strict adjacent inversion preserves that invariant after a swap. Stopping proves sortedness of the extended prefix.
- [InsertionFuel.lean](InsertionFuel.lean) charges one visit per executed header, including the failed final outer test. With width n, each outer iteration has room for at most n inner visits. The measure decreases on entry, shift and advance. The initial bound is (n + 1)².
- [Insertion.lean](Insertion.lean) combines the measure and invariants by induction on fuel. The [audit](../../internal/core/insertion_prototype_test.go) checks the combined theorem in a downstream module.

A future source proof must account for signed machine arithmetic. In particular, the outer initialization evaluates `a+1` before testing the interval. Establish representability for the chosen Go domain or model wrapping explicitly. The mathematical fuel calculation belongs to the verifier.
