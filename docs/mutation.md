# Milestone 4 · A writable slice

The first target is the installed Go 1.26.12 implementation of `slices.Reverse[[]uint64, uint64]`. Its [contract](../internal/contracts/reverse.lean) quantifies over all representable lengths. Values are Lean naturals, which cover every uint64 because the algorithm only moves elements.

## Replay

```sh
go build -o /tmp/vergo ./cmd/vergo
/tmp/vergo obligations -profile mutable -spec reverse -pkg slices -func Reverse > /tmp/reverse.json
for arch in 386 amd64; do
  GOOS=linux GOARCH=$arch /tmp/vergo check -profile mutable -spec reverse \
    -pkg slices -func Reverse -proof examples/slices/Reverse.proof
  GOOS=linux GOARCH=$arch /tmp/vergo check -profile mutable -spec reverse-range \
    -pkg slices -func reverseRangeOrdered -proof examples/slices/ReverseRange.proof
  GOOS=linux GOARCH=$arch /tmp/vergo check -profile mutable -spec insertion \
    -pkg slices -func insertionSortOrdered -helper-proof examples/ordered/Less.proof \
    -proof examples/slices/InsertionSort.proof
  GOOS=linux GOARCH=$arch /tmp/vergo check -profile mutable -spec partial-insertion \
    -pkg slices -func partialInsertionSortOrdered -helper-proof examples/ordered/Less.proof \
    -proof examples/slices/PartialInsertion.proof
  GOOS=linux GOARCH=$arch /tmp/vergo check -profile mutable -spec partition-equal \
    -pkg slices -func partitionEqualOrdered -helper-proof examples/ordered/Less.proof \
    -proof examples/slices/PartitionEqual.proof
  GOOS=linux GOARCH=$arch /tmp/vergo check -profile mutable -spec partition \
    -pkg slices -func partitionOrdered -helper-proof examples/ordered/Less.proof \
    -proof examples/slices/Partition.proof
  GOOS=linux GOARCH=$arch /tmp/vergo check -profile mutable -spec sift-down \
    -pkg slices -func siftDownOrdered -helper-proof examples/ordered/Less.proof \
    -proof examples/slices/SiftDown.proof
  GOOS=linux GOARCH=$arch /tmp/vergo check -profile mutable -spec break-patterns \
    -pkg slices -func breakPatternsOrdered -proof examples/slices/BreakPatterns.proof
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

The [Go evaluator](../internal/core/eval.go) copies on store for clarity. It can take quadratic time on a linear Go loop. The executable Lean path uses `List.set`. The quotation applies a typed list update through the shared interpreter. Both paths guard signed indices before converting to natural numbers. The packet identifies each store with `write_bounds` and the exterior preservation goal with `frame`.

## What the theorem says

The [proof](../examples/slices/Reverse.proof) maintains the original values between the two cursors and reversed values outside them. The indices sum to the original length minus one. A swap advances both boundaries, keeps the length fixed and decreases the unprocessed width by two. The proof accounts for the final test, the empty slice with right cursor −1 and an untouched odd center.

The caller supplies a backing list and bounds satisfying `0 ≤ lo ≤ hi ≤ length`. The model splits the list, runs the extracted function on the window and rejoins the exterior. The contract proves that the resulting list has the original length, its prefix through `lo` and suffix from `hi` are unchanged, and its middle equals the reversed input window. Invalid bounds yield `none`. The success theorem excludes these calls.

This frame relies on the loader admitting only accesses through the single input region. The wrapper models a caller lending this region. Exclusivity is assumed at the external boundary. There is no general ownership analysis, heap identity, capacity model, append, escaping address, reslicing, concurrent observer or mutable interprocedural call. The generator and interpreter share the list representation and Lean list primitives. See the [trust boundary](consolidation.md#what-lean-checks).

The [CLI tests](../cmd/vergo/mutable_test.go) replay the proof after renaming the function. The sequential source mutant passes agreement and fails the contract proof. A separate [renderer test](../internal/core/mutable_render_test.go) corrupts only the executable swap. Lean rejects agreement with the fixed quotation. The same tests compare native Go to generated Lean on empty, singleton, odd, even and offset windows.

## Reversal with explicit bounds

The private helper `slices.reverseRangeOrdered` receives the entire backing slice plus two signed Go ints. Vergo loads its actual body and initializes the cursors from `a` and `b-1`. The [contract](../internal/contracts/reverse-range.lean) restricts calls to representable lengths and valid half-open intervals. The helper itself can do nothing for some invalid calls, so callers must establish those preconditions.

The [proof](../examples/slices/ReverseRange.proof) tracks the mirror equation `i + j = lo + hi - 1` in mathematical integers. The Go code never adds the two bounds. For each index outside the cursors, memory agrees with the expected final array, including its untouched exterior. At termination the middle, if present, maps to itself. A window permutation lifts to a whole-array permutation by keeping the same prefix and suffix.

The [negative test](../cmd/vergo/mutable_test.go) changes the starting index to zero. For `[9,8,7,9,8,6]` and `[3,5)`, the wrong result is `[8,9,7,8,9,6]`. The window is reversed correctly and all values are preserved, but the prefix changed. Lean proves the negation of the contract on this implementation. A separate executable-only mutation fails agreement with the fixed quotation.

The [native test](../internal/core/range_render_test.go) exposes the private helper through a temporary host Go overlay for 37 concrete windows. Lean replays every result on both target widths. Extraction uses the unmodified Go installation. The [IR test](../internal/core/range_eval_test.go) checks every valid window of 122 input lists against reversal of a subview.

## Insertion sort from nested SSA

The [algorithm proof](../examples/slices/InsertionSort.proof) checks the ordinary insertion helper in Go 1.26.12. The loader identifies two loop headers by dominance, reconstructs each natural loop and requires containment. It selects phi inputs by the incoming predecessor. A Boolean slot chooses the current header. The two signed cursors and the current memory version complete the state. The same typed branches, simultaneous transitions and Lean interpreter serve both loops.

| Edge | State change | Proof obligation |
|---|---|---|
| Initialize | Outer cursor starts at lo + 1 | Initial addition fits the signed target |
| Enter inner loop | Copy i into j | The prefix before the moving key is sorted |
| Shift left | Swap adjacent entries and decrement j | Both reads are safe, the permutation and frame hold, and the key invariant advances |
| Stop shifting | Increment i and return to the outer header | The extended prefix is sorted |
| Finish | Return current memory | Sorted window, preserved length, permutation and exact exterior |

The condition `j > lo` guards both reads and the call to `cmp.Less`. The helper proof binds the actual comparator loaded by SSA. The caller imports [swap lemmas](../internal/contracts/InsertionStep.lean) and a [decreasing measure](../internal/contracts/InsertionFuel.lean). With n equal to the length of the entire slice, the generated Lean driver uses (n + 1)² header visits as its budget. The proof bounds required visits using the narrower window width. The Go evaluator saturates its uint64 budget if the mathematical square would overflow. Neither measure predicts wall-clock time.

The [contract](../internal/contracts/insertion.lean) covers all natural element values, including every uint64, because the helper only compares and moves them. It requires 0 ≤ lo ≤ hi ≤ length, length below the signed target limit, and lo + 1 below that limit. The last condition excludes initialization overflow even for an empty interval at the maximum signed index. Stability is outside the contract.

The [differential tests](../internal/core/insertion_test.go) compare all windows in a small corpus with a native subrange sort and replay the private helper through a host-only overlay. Changing a header transfer on the executable side breaks agreement. Reversing the comparator in Go still validates translation. The [CLI regression](../cmd/vergo/insertion_test.go) proves that the changed program violates sortedness on [2, 1].

The [shared loop planner](../internal/core/loop_plan.go) computes live values by propagating uses backward to a fixed point. A phi reads its operands on the incoming edges. The two-header layout has room for two simultaneous integer values. An inner cursor can reuse an outer slot only when their lifetimes do not overlap. [Regression cases](../internal/core/nested_cursor_test.go) check selection by use, distinct incoming edges and rejection when both outer cursors are needed. A [second fixture](../internal/core/nested_loops_test.go) uses ascending indices and no comparator. Arbitrary sibling loops, extra phis, untracked live values, reslicing and calls that borrow the slice remain unsupported. The loader accepts direct acyclic scalar comparator graphs. A proof of sortedness for this specification additionally requires `cmp.Less`.

## Partial insertion sort

The [contract](../internal/contracts/partial-insertion.lean) requires a valid nonempty window in a representable slice. For `lo > 0`, every value in the window must be at least the value at `lo-1`. This condition prevents an adjacent inversion from carrying the left shift across the boundary. The [proof](../examples/slices/PartialInsertion.proof) guarantees successful completion, length, permutation, exact exterior and preservation of that bound. A true flag additionally guarantees pairwise nondecreasing order in the window.

The outer loop encloses a scan and two optional shifts. Two Boolean slots select a header. Three signed slots hold the scan position, repair count and local shift cursor. The allocator carries values used only on later incoming edges, as exercised by an [independent fixture](../internal/core/enclosed_loops_test.go). The [arithmetic checks](../internal/core/signed_difference_test.go) cover both signed endpoints and both overflow directions. The Lean model signals invalid arithmetic outside the signed range. The proof discharges these guards for all inputs covered by the contract.

The [invariants and progress lemmas](../internal/contracts/PartialStep.lean) track a sorted prefix, reuse the moving-key invariant during a left shift and bound the number of header visits by `20 * (length + 1)`. This budget covers five repair attempts. It is a sufficient proof bound, with saturation in the Go evaluator. The helper can return false immediately after the fifth repair even when the window has become sorted.

[Native differential tests](../internal/core/partial_insertion_test.go) compare the Boolean and entire slice with both IR targets on 1,549 short windows including empty intervals, ten selected examples and four longer cases. The tests also replay selected examples in Lean. Empty windows and inputs violating the predecessor bound are observations outside the theorem. Changing only the executable success flag breaks agreement. Changing the early Go return for short unsorted windows preserves translation agreement and [violates the contract](../cmd/vergo/partial_insertion_test.go) on `[2,1]`.

## Equal-pivot partition

The [contract](../internal/contracts/partition-equal.lean) requires a representable slice length, `lo ≤ pivot < hi ≤ length` and a pivot value no greater than any element in the window. The helper moves that pivot to the front. The [proof](../examples/slices/PartitionEqual.proof) tracks the original value even when its old position changes. It proves successful return with `lo < split ≤ hi`, equality to the pivot on `[lo, split)`, strictly greater values on `[split, hi)`, preserved length and multiplicities, and exact prefix and suffix preservation.

The left and right scans share two SSA headers. Each incoming edge supplies its own phi values. The [invariant](../internal/contracts/Partition.lean) leaves only `[i, j+1)` unclassified. If the right scan begins with a nonempty interval, the left cursor points at a strictly greater value. Twice the unclassified width plus two for the left phase or one for the right phase decreases even when the scan changes direction without moving a cursor. The initial bound of twice the window width fits the existing quadratic driver budget.

For `[8,3,1,4,9]`, window `[1,4)` and pivot index 1, Go returns split 3 and leaves the slice unchanged. The left region contains 1 alongside 3. The [native replay](../internal/core/partition_equal_test.go) includes this counterexample among six cases checked against both IR and Lean. It also compares native Go and both IR targets for all 1,929 nonempty window and pivot choices on lists of length up to four over zero, one and the maximum uint64. Changing only the executable split breaks agreement. Changing the Go return to `j` passes agreement but [violates the contract](../cmd/vergo/partition_equal_test.go) on a singleton.

The [caller theorem](../research/m4/PartitionCaller.lean) assumes valid bounds, `lo > 0` and a predecessor no greater than every in-range value. The actual comparator returning false for predecessor less than pivot then forces equality. Applying the helper proof to the interpreted program gives a strictly smaller remaining window, with its new predecessor strictly below every remaining value. Establishing the incoming bound on each path through `pdqsortOrdered` remains open.

## Ordinary partition

The [contract](../internal/contracts/partition-ordered.lean) allows every pivot inside a valid nonempty window of representable length. The [proof](../examples/slices/Partition.proof) returns a position `mid` in that window, a Boolean and the entire output. The original pivot is at `mid`. Values in `[lo,mid)` are strictly smaller and those in `[mid+1,hi)` are greater or equal. The result preserves length, multiplicities and both exterior regions.

The [SSA loader](../internal/core/loop_plan.go) follows four headers in dominance order. The first two are sequential, each with one cursor phi. The initial right cursor is computed before the left scan and stays live through it. An interior swap starts the nested pair. Two Boolean slots select the scan direction and whether the first pass is still active. Both passes share the same two signed cursors, memory slot and decreasing measure used by the equal-pivot proof. This covers a specific control-flow shape. The allocator rejects excess live values and unresolved incoming operands.

The [Ready predicate](../internal/contracts/Ordinary.lean) describes the window after swapping the pivot to `lo`. Among the remaining positions, no value greater than or equal to the pivot may precede a smaller value. The proof shows that `alreadyPartitioned` is true exactly when Ready holds. In that case the final swap of `mid` and `lo` on this intermediate slice gives the exact result. An interior swap witnesses a violation of Ready on the first pass.

The [caller theorem](../research/m4/OrdinaryCaller.lean) uses permutation and exact exterior equality to cancel the prefix and suffix. It derives the returned index from the number of original window elements strictly below the pivot. Both child windows shrink. The left child inherits the parent's predecessor bound, vacuous at index zero, and the right child gets the pivot as its lower bound. These are facts immediately after partitioning. The proof does not yet track the effects of intervening calls in `pdqsortOrdered`.

[Native differential tests](../internal/core/partition_test.go) compare all three outputs on 1,929 small window and pivot combinations plus six selected examples, including repeated swaps. The six examples also run in Lean on both target widths. Changing the executable flag alone breaks agreement. [Changing the early Go return to false](../cmd/vergo/partition_test.go) preserves translation agreement, but Lean refutes the contract on a singleton.

## Sift-down

The [contract](../internal/contracts/sift-down.lean) takes a representable slice and a window `[lo, hi)` whose elements live at `first + k`. It assumes `lo ≤ hi`, `first + hi` inside the slice and `2 * hi` representable. `Below` says that every parent in `(lo, hi)` is already at most its in-range children. The [proof](../examples/slices/SiftDown.proof) uses the installed `cmp.Less` and shows successful return, a permutation, the same prefix before `first + lo`, the same suffix from `first + hi`, and `HeapAt` on the whole window. Child heaps are an assumption, not a consequence of an earlier call. `heapSortOrdered` still has to establish them.

[Native replay](../internal/core/sift_down_test.go) compares the helper with Go on an empty window, a singleton, equal children, a nonzero offset and a longer descent, on both target widths. Changing the executable child doubling from `2 *` to `3 *` still has a concrete result and breaks agreement with the unchanged quotation. [Reversing the sibling comparison in Go](../cmd/vergo/sift_down_test.go) preserves translation and fails the contract on `[1, 2, 3]`.

## Pattern breaking

The [contract](../internal/contracts/break-patterns.lean) requires a representable length and `lo ≤ hi ≤ length`. The [proof](../examples/slices/BreakPatterns.proof) returns successfully with the same length, a permutation and an unchanged exterior. The xorshift state is a non-escaping `*uint64` receiver. `bits.Len` is the real standard-library function, checked through the [length lemmas](../internal/contracts/BitsLen.lean) and the byte table in the installed source. The proof does not constrain which indices are swapped beyond the frame and the permutation. `pdqsortOrdered` still has to apply that result.

## Sorting dependencies

Source inventory for Go 1.26.12 in `slices/sort.go` and `slices/zsortordered.go`. The remaining work includes proving each helper and checking its use by callers.

| Call path | Needed next |
|---|---|
| Sort → pdqsortOrdered | `bits.Len`, shrinking partition ranges, recursive and iterative paths, fallback budget |
| pdqsortOrdered → reverseRangeOrdered | Helper proved. The caller still needs to discharge its bounds and apply the frame. |
| pdqsortOrdered → insertionSortOrdered | Helper proved. Bind the result at the short-range exit of pdqsortOrdered. |
| pdqsortOrdered → heapSortOrdered → siftDownOrdered | Helper proved. Establish the child-heap assumption and apply the returned frame in heap sort. |
| pdqsortOrdered → partitionEqualOrdered | Helper proved. Establish the predecessor bound at the call. |
| pdqsortOrdered → partitionOrdered | Helper proved. Apply the two child bounds across recursive calls. |
| pdqsortOrdered → choosePivotOrdered → medianAdjacentOrdered, medianOrdered, order2Ordered | Local pointer to the swap counter and ordering hints |
| pdqsortOrdered → breakPatternsOrdered | Helper proved. Apply the permutation and frame at the call. |
| pdqsortOrdered → partialInsertionSortOrdered | Helper proved. Establish the bound at the call and [retain writes on false](../research/m4/README.md#partial-insertion-sort). |

The [frame probe](../research/m4/frame_probe.py) uses a temporary Go overlay to expose two private helpers without editing the toolchain. For a window [1, 51) starting with 2, 3, 1 and then 4 through 50, the ordinary insertion helper preserves a preceding 9. The partial helper shifts left while its cursor is at least 1. It moves the 1 into index 0, producing a prefix of 1, 9, 2, 3. Replacing the preceding 9 with 0 preserves that exterior element.

This refutes a bounds-only frame contract for the partial helper in isolation. The [Lean witness](../research/m4/PartialCounterexample.lean) checks that the out-of-contract example also returns true with an unsorted window. The proof requires the predecessor bound, which still needs to be established at each call. The experiment makes no claim about a failure of public Sort.
