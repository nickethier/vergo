# Milestone 4 · A writable slice

The first target is the installed Go 1.26.12 implementation of `slices.Reverse[[]uint64, uint64]`. Its [contract](../internal/contracts/reverse.lean) quantifies over all representable lengths. Values are Lean naturals, which cover every uint64 because the algorithm only moves elements.

## Replay

```sh
go build -o /tmp/vergo ./cmd/vergo
/tmp/vergo obligations -profile mutable -spec reverse -pkg slices -func Reverse > /tmp/reverse.json
for arch in 386 amd64; do
  GOOS=linux GOARCH=$arch /tmp/vergo check -profile mutable -spec reverse \
    -pkg slices -func Reverse -proof examples/slices/Reverse.proof
done
python3 research/m4/frame_probe.py
```

The CLI runs on the host. The selected architecture controls Go source selection, index width and the independent contract limit. A successful check reports `model_proved` and `mutable_ir_model_agreement`.

## Memory and control flow

The loader retains Go's evaluation order. A writable program has one slice parameter and a synthetic slice result for the post-state of the void Go function. A final loop slot carries the current contents. An indexed address checks bounds when formed. A later load reads the version current at dereference. A store produces a new version and leaves prior values available to SSA expressions.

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

## Sorting dependencies

Source inventory for Go 1.26.12 in `slices/sort.go` and `slices/zsortordered.go`. These are future proof targets.

| Call path | Needed next |
|---|---|
| Sort → pdqsortOrdered | `bits.Len`, shrinking partition ranges, recursive and iterative paths, fallback budget |
| pdqsortOrdered → reverseRangeOrdered | Two signed bound parameters and an offset mirror invariant on the entire slice |
| pdqsortOrdered → insertionSortOrdered | Nested loops, short-circuit guards, `cmp.Less`, adjacent swap permutation and sorted prefix |
| pdqsortOrdered → heapSortOrdered → siftDownOrdered | Heap invariant and child arithmetic |
| pdqsortOrdered → partitionOrdered, partitionEqualOrdered | Partition summaries, progress and duplicate handling |
| pdqsortOrdered → choosePivotOrdered → medianAdjacentOrdered, medianOrdered, order2Ordered | Local pointer to the swap counter and ordering hints |
| pdqsortOrdered → breakPatternsOrdered | xorshift.Next, nextPowerOfTwo and safe index reduction |
| pdqsortOrdered → partialInsertionSortOrdered | A predecessor bound inherited from partitioning |

The [frame probe](../research/m4/frame_probe.py) uses a temporary Go overlay to expose two private helpers without editing the toolchain. For a window [1, 51) starting with 2, 3, 1 and then 4 through 50, the ordinary insertion helper preserves a preceding 9. The partial helper shifts left while its cursor is at least 1. It moves the 1 into index 0, producing a prefix of 1, 9, 2, 3. Replacing the preceding 9 with 0 preserves that exterior element.

This refutes a bounds-only frame contract for the partial helper in isolation. For a nonzero lower bound, try requiring the predecessor to be no greater than every in-range value. Prove that condition at each call before using the helper summary. The experiment makes no claim about a failure of public Sort.
