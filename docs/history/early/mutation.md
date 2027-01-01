# Milestone 4 · A writable slice
Historical, not current behavior.

The first target is the installed Go 1.26.12 implementation of `slices.Reverse[[]uint64, uint64]`. Its [contract](../../../internal/contracts/reverse.lean) quantifies over all representable lengths. Values are Lean naturals, which cover every uint64 because the algorithm only moves elements.

## Replay

```sh
go build -o /tmp/vergo ./cmd/vergo
/tmp/vergo obligations -profile mutable -spec reverse -pkg slices -func Reverse > /tmp/reverse.json
for arch in 386 amd64; do
  GOOS=linux GOARCH=$arch /tmp/vergo check -profile mutable -spec reverse \
    -pkg slices -func Reverse -proof stdlib/slices/Reverse.proof
  GOOS=linux GOARCH=$arch /tmp/vergo check -profile mutable -spec reverse-range \
    -pkg slices -func reverseRangeOrdered -proof stdlib/slices/ReverseRange.proof
  GOOS=linux GOARCH=$arch /tmp/vergo check -profile mutable -spec insertion \
    -pkg slices -func insertionSortOrdered -helper-proof stdlib/cmp/Less.proof \
    -proof stdlib/slices/InsertionSort.proof
  GOOS=linux GOARCH=$arch /tmp/vergo check -profile mutable -spec partial-insertion \
    -pkg slices -func partialInsertionSortOrdered -helper-proof stdlib/cmp/Less.proof \
    -proof stdlib/slices/PartialInsertion.proof
  GOOS=linux GOARCH=$arch /tmp/vergo check -profile mutable -spec partition-equal \
    -pkg slices -func partitionEqualOrdered -helper-proof stdlib/cmp/Less.proof \
    -proof stdlib/slices/PartitionEqual.proof
  GOOS=linux GOARCH=$arch /tmp/vergo check -profile mutable -spec partition \
    -pkg slices -func partitionOrdered -helper-proof stdlib/cmp/Less.proof \
    -proof stdlib/slices/Partition.proof
done
python3 research/m4/frame_probe.py
```

The CLI runs on the host. The selected architecture controls Go source selection, index width and the independent contract limit. A successful check reports `model_proved` and `mutable_ir_model_agreement`.

## Memory and control flow

The loader retains Go's evaluation order. A writable program has one slice parameter, optional signed integer arguments and a synthetic final result for the updated slice. When the function directly stores through the slice and returns a `bool`, an `int` or `(int, bool)`, the Go results precede the updated slice in the tuple. A final loop slot carries the current contents. An indexed address checks bounds when formed. A later load reads the version current at dereference. A store produces a new version and leaves prior values available to SSA expressions.

| Go body on input [1, 2] | Source of the second write | Result |
|---|---|---|
| `s[i], s[j] = s[j], s[i]` | Left element before either write | [2, 1] |
| `s[i] = s[j]` followed by `s[j] = s[i]` | Left element after the first write | [2, 2] |

The [Go evaluator](../../../internal/core/eval.go) copies on store for clarity. It can take quadratic time on a linear Go loop. The executable Lean path uses `List.set`. The quotation applies a typed list update through the shared interpreter. Both paths guard signed indices before converting to natural numbers. The packet identifies each store with `write_bounds` and the exterior preservation goal with `frame`.

## What the theorem says

The [proof](../../../stdlib/slices/Reverse.proof) maintains the original values between the two cursors and reversed values outside them. The indices sum to the original length minus one. A swap advances both boundaries, keeps the length fixed and decreases the unprocessed width by two. The proof accounts for the final test, the empty slice with right cursor −1 and an untouched odd center.

The caller supplies a backing list and bounds satisfying `0 ≤ lo ≤ hi ≤ length`. The model splits the list, runs the extracted function on the window and rejoins the exterior. The contract proves that the resulting list has the original length, its prefix through `lo` and suffix from `hi` are unchanged, and its middle equals the reversed input window. Invalid bounds yield `none`. The success theorem excludes these calls.

This frame relies on the loader admitting only accesses through the single input region. The wrapper models a caller lending this region. Exclusivity is assumed at the external boundary. There is no general ownership analysis, heap identity, capacity model, append, escaping address, reslicing or concurrent observer. The sorting proofs below also cover direct calls that return updated slice contents. The generator and interpreter share the list representation and Lean list primitives. See the [trust boundary](../merged/consolidation.md#what-lean-checks).

The [CLI tests](../../../cmd/vergo/mutable_test.go) replay the proof after renaming the function. The sequential source mutant passes agreement and fails the contract proof. A separate [renderer test](../../../internal/core/mutable_render_test.go) corrupts only the executable swap. Lean rejects agreement with the fixed quotation. The same tests compare native Go to generated Lean on empty, singleton, odd, even and offset windows.

## Reversal with explicit bounds

The private helper `slices.reverseRangeOrdered` receives the entire backing slice plus two signed Go ints. Vergo loads its actual body and initializes the cursors from `a` and `b-1`. The [contract](../../../internal/contracts/reverse-range.lean) restricts calls to representable lengths and valid half-open intervals. The helper itself can do nothing for some invalid calls, so callers must establish those preconditions.

The [proof](../../../stdlib/slices/ReverseRange.proof) tracks the mirror equation `i + j = lo + hi - 1` in mathematical integers. The Go code never adds the two bounds. For each index outside the cursors, memory agrees with the expected final array, including its untouched exterior. At termination the middle, if present, maps to itself. A window permutation lifts to a whole-array permutation by keeping the same prefix and suffix.

The [negative test](../../../cmd/vergo/mutable_test.go) changes the starting index to zero. For `[9,8,7,9,8,6]` and `[3,5)`, the wrong result is `[8,9,7,8,9,6]`. The window is reversed correctly and all values are preserved, but the prefix changed. Lean proves the negation of the contract on this implementation. A separate executable-only mutation fails agreement with the fixed quotation.

The [native test](../../../internal/core/range_render_test.go) exposes the private helper through a temporary host Go overlay for 37 concrete windows. Lean replays every result on both target widths. Extraction uses the unmodified Go installation. The [IR test](../../../internal/core/range_eval_test.go) checks every valid window of 122 input lists against reversal of a subview.

## Insertion sort from nested SSA

The [algorithm proof](../../../stdlib/slices/InsertionSort.proof) checks the ordinary insertion helper in Go 1.26.12. The loader identifies two loop headers by dominance, reconstructs each natural loop and requires containment. It selects phi inputs by the incoming predecessor. A Boolean slot chooses the current header. The two signed cursors and the current memory version complete the state. The same typed branches, simultaneous transitions and Lean interpreter serve both loops.

| Edge | State change | Proof obligation |
|---|---|---|
| Initialize | Outer cursor starts at lo + 1 | Initial addition fits the signed target |
| Enter inner loop | Copy i into j | The prefix before the moving key is sorted |
| Shift left | Swap adjacent entries and decrement j | Both reads are safe, the permutation and frame hold, and the key invariant advances |
| Stop shifting | Increment i and return to the outer header | The extended prefix is sorted |
| Finish | Return current memory | Sorted window, preserved length, permutation and exact exterior |

The condition `j > lo` guards both reads and the call to `cmp.Less`. The helper proof binds the actual comparator loaded by SSA. The caller imports [swap lemmas](../../../internal/contracts/InsertionStep.lean) and a [decreasing measure](../../../internal/contracts/InsertionFuel.lean). With n equal to the length of the entire slice, the generated Lean driver uses (n + 1)² header visits as its budget. The proof bounds required visits using the narrower window width. The Go evaluator saturates its uint64 budget if the mathematical square would overflow. Neither measure predicts wall-clock time.

The [contract](../../../internal/contracts/insertion.lean) covers all natural element values, including every uint64, because the helper only compares and moves them. It requires 0 ≤ lo ≤ hi ≤ length, length below the signed target limit, and lo + 1 below that limit. The last condition excludes initialization overflow even for an empty interval at the maximum signed index. Stability is outside the contract.

The [differential tests](../../../internal/core/insertion_test.go) compare all windows in a small corpus with a native subrange sort and replay the private helper through a host-only overlay. Changing a header transfer on the executable side breaks agreement. Reversing the comparator in Go still validates translation. The [CLI regression](../../../cmd/vergo/insertion_test.go) proves that the changed program violates sortedness on [2, 1].

The [shared loop planner](../../../internal/core/loop_plan.go) computes live values by propagating uses backward to a fixed point. A phi reads its operands on the incoming edges. The two-header layout has room for two simultaneous integer values. An inner cursor can reuse an outer slot only when their lifetimes do not overlap. [Regression cases](../../../internal/core/nested_cursor_test.go) check selection by use, distinct incoming edges and rejection when both outer cursors are needed. A [second fixture](../../../internal/core/nested_loops_test.go) uses ascending indices and no comparator. Arbitrary sibling loops, extra phis, untracked live values, reslicing and calls that borrow the slice remain unsupported. The loader accepts direct acyclic scalar comparator graphs. A proof of sortedness for this specification additionally requires `cmp.Less`.

## Partial insertion sort

The [contract](../../../internal/contracts/partial-insertion.lean) requires a valid nonempty window in a representable slice. For `lo > 0`, every value in the window must be at least the value at `lo-1`. This condition prevents an adjacent inversion from carrying the left shift across the boundary. The [proof](../../../stdlib/slices/PartialInsertion.proof) guarantees successful completion, length, permutation, exact exterior and preservation of that bound. A true flag additionally guarantees pairwise nondecreasing order in the window.

The outer loop encloses a scan and two optional shifts. Two Boolean slots select a header. Three signed slots hold the scan position, repair count and local shift cursor. The allocator carries values used only on later incoming edges, as exercised by an [independent fixture](../../../internal/core/enclosed_loops_test.go). The [arithmetic checks](../../../internal/core/signed_difference_test.go) cover both signed endpoints and both overflow directions. The Lean model signals invalid arithmetic outside the signed range. The proof discharges these guards for all inputs covered by the contract.

The [invariants and progress lemmas](../../../internal/contracts/PartialStep.lean) track a sorted prefix, reuse the moving-key invariant during a left shift and bound the number of header visits by `20 * (length + 1)`. This budget covers five repair attempts. It is a sufficient proof bound, with saturation in the Go evaluator. The helper can return false immediately after the fifth repair even when the window has become sorted.

[Native differential tests](../../../internal/core/partial_insertion_test.go) compare the Boolean and entire slice with both IR targets on 1,549 short windows including empty intervals, ten selected examples and four longer cases. The tests also replay selected examples in Lean. Empty windows and inputs violating the predecessor bound are observations outside the theorem. Changing only the executable success flag breaks agreement. Changing the early Go return for short unsorted windows preserves translation agreement and [violates the contract](../../../cmd/vergo/partial_insertion_test.go) on `[2,1]`.

## Equal-pivot partition

The [contract](../../../internal/contracts/partition-equal.lean) requires a representable slice length, `lo ≤ pivot < hi ≤ length` and a pivot value no greater than any element in the window. The helper moves that pivot to the front. The [proof](../../../stdlib/slices/PartitionEqual.proof) tracks the original value even when its old position changes. It proves successful return with `lo < split ≤ hi`, equality to the pivot on `[lo, split)`, strictly greater values on `[split, hi)`, preserved length and multiplicities, and exact prefix and suffix preservation.

The left and right scans share two SSA headers. Each incoming edge supplies its own phi values. The [invariant](../../../internal/contracts/Partition.lean) leaves only `[i, j+1)` unclassified. If the right scan begins with a nonempty interval, the left cursor points at a strictly greater value. Twice the unclassified width plus two for the left phase or one for the right phase decreases even when the scan changes direction without moving a cursor. The initial bound of twice the window width fits the existing quadratic driver budget.

For `[8,3,1,4,9]`, window `[1,4)` and pivot index 1, Go returns split 3 and leaves the slice unchanged. The left region contains 1 alongside 3. The [native replay](../../../internal/core/partition_equal_test.go) includes this counterexample among six cases checked against both IR and Lean. It also compares native Go and both IR targets for all 1,929 nonempty window and pivot choices on lists of length up to four over zero, one and the maximum uint64. Changing only the executable split breaks agreement. Changing the Go return to `j` passes agreement but [violates the contract](../../../cmd/vergo/partition_equal_test.go) on a singleton.

The [caller theorem](../../../research/m4/PartitionCaller.lean) assumes valid bounds, `lo > 0` and a predecessor no greater than every in-range value. The actual comparator returning false for predecessor less than pivot then forces equality. Applying the helper proof to the interpreted program gives a strictly smaller remaining window, with its new predecessor strictly below every remaining value. The [pdqsort proof](../../../stdlib/slices/PdqSort.proof) establishes the incoming bound at the call.

## Ordinary partition

The [contract](../../../internal/contracts/partition-ordered.lean) allows every pivot inside a valid nonempty window of representable length. The [proof](../../../stdlib/slices/Partition.proof) returns a position `mid` in that window, a Boolean and the entire output. The original pivot is at `mid`. Values in `[lo,mid)` are strictly smaller and those in `[mid+1,hi)` are greater or equal. The result preserves length, multiplicities and both exterior regions.

The [SSA loader](../../../internal/core/loop_plan.go) follows four headers in dominance order. The first two are sequential, each with one cursor phi. The initial right cursor is computed before the left scan and stays live through it. An interior swap starts the nested pair. Two Boolean slots select the scan direction and whether the first pass is still active. Both passes share the same two signed cursors, memory slot and decreasing measure used by the equal-pivot proof. This covers a specific control-flow shape. The allocator rejects excess live values and unresolved incoming operands.

The [Ready predicate](../../../internal/contracts/Ordinary.lean) describes the window after swapping the pivot to `lo`. Among the remaining positions, no value greater than or equal to the pivot may precede a smaller value. The proof shows that `alreadyPartitioned` is true exactly when Ready holds. In that case the final swap of `mid` and `lo` on this intermediate slice gives the exact result. An interior swap witnesses a violation of Ready on the first pass.

The [caller theorem](../../../research/m4/OrdinaryCaller.lean) uses permutation and exact exterior equality to cancel the prefix and suffix. It derives the returned index from the number of original window elements strictly below the pivot. Both child windows shrink. The left child inherits the parent's predecessor bound, vacuous at index zero, and the right child gets the pivot as its lower bound. These are facts immediately after partitioning. The [pdqsort proof](../../../stdlib/slices/PdqSort.proof) carries those bounds across the intervening calls.

[Native differential tests](../../../internal/core/partition_test.go) compare all three outputs on 1,929 small window and pivot combinations plus six selected examples, including repeated swaps. The six examples also run in Lean on both target widths. Changing the executable flag alone breaks agreement. [Changing the early Go return to false](../../../cmd/vergo/partition_test.go) preserves translation agreement, but Lean refutes the contract on a singleton.

## Sorting dependencies

These proofs use the actual Go 1.26.12 bodies in `slices/sort.go` and `slices/zsortordered.go`.

### `siftDownOrdered`

[SiftDown.proof](../../../stdlib/slices/SiftDown.proof) restores the heap beneath the starting root when its child heaps are valid. It proves length, permutation and the exterior frame, and checks signed child arithmetic under `2 * hi < Target.intLimit`.

### `heapSortOrdered`

[HeapSort.proof](../../../stdlib/slices/HeapSort.proof) composes sift-down over heap construction and extraction, including the final zero-length sift. It proves a sorted window, preserved length and permutation, and an exact exterior under `2 * (hi - lo) < Target.intLimit`.

### `choosePivotOrdered`

[ChoosePivot.proof](../../../stdlib/slices/ChoosePivot.proof) checks the local swap counter through `order2Ordered`, `medianOrdered` and `medianAdjacentOrdered`. It proves an in-range pivot and a valid hint tag for a nonempty window. The model is read-only; the theorem does not assess pivot quality.

The `choose-pivot` adapter and its enclosing `pdqsort` and `sort` proofs require representable intermediate indices. Their Lean guards reject overflow with `none`. Ordinary `auto` rendering and Eval use wrapping Go arithmetic for acyclic functions, including functions with the same signature. The legacy writable loop adapter retains checked index transitions.

### `breakPatternsOrdered`

[BreakPatterns.proof](../../../stdlib/slices/BreakPatterns.proof) checks xorshift, the extracted `bits.Len`, the power-of-two mask and index reduction. Every swap stays in the window, preserving length, permutation and the exterior. No distribution property is claimed.

### `pdqsortOrdered`

[PdqSort.proof](../../../stdlib/slices/PdqSort.proof) uses decreasing window width to prove a sorted permutation with an exact exterior. It threads the returned memory through the helper calls, including writes on a false partial insertion, and preserves the predecessor bounds needed by the duplicate path and both recursion orders. The zero-budget path uses proved heap sort.

### Public `slices.Sort`

[Sort.proof](../../../stdlib/slices/Sort.proof) checks the `math/bits.Len(uint(len(xs)))` depth budget and applies the proved driver at `[0, len(xs))`, where the predecessor condition is vacuous. Under `2 * xs.length < Target.intLimit`, the implementation terminates with a same-length nondecreasing permutation. Every allocatable `[]uint64` on these targets satisfies the bound because its elements occupy eight bytes. The claim excludes stability, complexity, other element types and the compiled binary.

The [CLI regression](../../../cmd/vergo/sort_test.go) changes the Go call to begin at index 1. The mutant passes `validate`, rejects the unchanged proof and leaves `[2, 1]` unsorted. Lean proves the negation of the contract on that mutant. A separate [renderer regression](../../../internal/core/sort_test.go) changes only the executable model and fails agreement.

### Public `slices.SortFunc`

The proofs in [stdlib/slices/sortfunc](../../../stdlib/slices/sortfunc) cover `slices.SortFunc` on `[]uint64` with a comparison of the upper 32 bits, so elements that differ can compare as equal. The contracts end in `-by-key` and state order about the [keys](../../../internal/contracts/SortKey.lean) of the list, and length, permutation and exterior about the list itself. The lemma libraries are the same, applied to the list of keys. Reversing, breaking patterns and choosing a pivot need no proof of their own, because their statements do not mention the order. [stdlib/README.md](../../../stdlib/README.md#sorting-other-types) explains why this covers other types and comparisons.

The [mutation test](../../../cmd/vergo/sort_func_test.go) stops the insertion sort one element early, turns the comparison around and lets it look at the wrong half. The proofs reject all three.

### Public `slices.SortStableFunc`

The same directory has the proofs for `slices.SortStableFunc`. [StableSort.lean](../../../internal/contracts/StableSort.lean) defines stability: for every key, the elements that have it are the same list before and after. It also holds the argument for the merge, which does not mention Go. Two cuts split a merge so that exchanging the blocks between them leaves two smaller merges. The proofs go bottom up: `swapRangeCmpFunc`, `rotateCmpFunc`, a stronger contract for the insertion sort, `symMergeCmpFunc` by induction on the width of the window, and `stableCmpFunc`.

`stableCmpFunc` has three loops and `symMergeCmpFunc` has five. For a function with these numbers of loops, the [planner](../../../internal/core/loop_plan.go) uses a general layout: Boolean slots with the number of the next loop, four or more signed registers, and the slice. It does not matter how the loops follow or contain each other. Up to eight loops fit. Values that stay alive from one loop to another must have type `int`, and functions with two or four loops keep the older layouts and their limits. The [tests](../../../internal/core/window_loops_test.go) compare such functions with compiled Go, including panics, and check what stays rejected.

### Sorting replay

From the repository root with Go 1.26.12 and Lean 4.22.0:

```sh
go build -o /tmp/vergo ./cmd/vergo
p=stdlib/slices
less=less=stdlib/cmp/Less.proof
for arch in 386 amd64; do
  replay() { GOOS=linux GOARCH=$arch /tmp/vergo check -pkg slices "$@"; }
  replay -profile mutable -spec sift-down -func siftDownOrdered \
    -proof "$p/SiftDown.proof" -helper-proof "$less"
  replay -profile mutable -spec heap-sort -func heapSortOrdered \
    -proof "$p/HeapSort.proof" -helper-proof "sift-down=$p/SiftDown.proof" -helper-proof "$less"
  replay -profile ordered -spec choose-pivot -func choosePivotOrdered \
    -proof "$p/ChoosePivot.proof" -helper-proof "$less"
  replay -profile mutable -spec break-patterns -func breakPatternsOrdered \
    -proof "$p/BreakPatterns.proof"
  set -- -helper-proof "$less" \
    -helper-proof "insertion=$p/InsertionSort.proof" \
    -helper-proof "heap-sort=$p/HeapSort.proof" -helper-proof "sift-down=$p/SiftDown.proof" \
    -helper-proof "break-patterns=$p/BreakPatterns.proof" -helper-proof "choose-pivot=$p/ChoosePivot.proof" \
    -helper-proof "reverse-range=$p/ReverseRange.proof" -helper-proof "partial-insertion=$p/PartialInsertion.proof" \
    -helper-proof "partition-equal=$p/PartitionEqual.proof" -helper-proof "partition=$p/Partition.proof"
  replay -profile mutable -spec pdqsort -func pdqsortOrdered -proof "$p/PdqSort.proof" "$@"
  replay -profile mutable -spec sort -func Sort -proof "$p/Sort.proof" \
    -helper-proof "pdqsort=$p/PdqSort.proof" "$@"
done
```

Public Sort reports `model_proved` with only `[propext, Classical.choice, Quot.sound]`. Its audit covers agreement for 39 helper bindings, including `Len`, `Len32` and `Len64`, and algorithm proofs for `pdqsortOrdered` and all 17 of its proof-bearing dependencies.

Observed wall seconds for `check` with a prebuilt CLI under concurrent local load. Each invocation includes Go extraction and fresh Lean module compilation and audit.

| Function | linux/386 | linux/amd64 |
|---|---:|---:|
| `siftDownOrdered` | 7.36 | 7.43 |
| `heapSortOrdered` | 9.77 | 9.82 |
| `choosePivotOrdered` | 3.88 | 3.88 |
| `breakPatternsOrdered` | 11.12 | 11.25 |
| `pdqsortOrdered` | 81.65 | 81.49 |
| `slices.Sort` | 90.39 | 90.00 |

### Why partial insertion needs a predecessor bound

The [frame probe](../../../research/m4/frame_probe.py) uses a temporary Go overlay to expose two private helpers without editing the toolchain. For a window [1, 51) starting with 2, 3, 1 and then 4 through 50, the ordinary insertion helper preserves a preceding 9. The partial helper shifts left while its cursor is at least 1. It moves the 1 into index 0, producing a prefix of 1, 9, 2, 3. Replacing the preceding 9 with 0 preserves that exterior element.

This refutes a bounds-only frame contract for the partial helper in isolation. The [Lean witness](../../../research/m4/PartialCounterexample.lean) checks that the out-of-contract example also returns true with an unsorted window. The proof requires the predecessor bound, which the pdqsort proof establishes at the call. The experiment makes no claim about a failure of public Sort.
