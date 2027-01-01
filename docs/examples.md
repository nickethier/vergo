# Vergo examples

The [examples index](../examples/README.md) lists every runnable folder.
Start with the [refund rule](../examples/rules/refund) or the
[deadline model](../examples/models/deadline).

The Lean contracts below run from the repository root. You need Go 1.26 or newer and Lean 4.22.0 on PATH.
Build the local CLI first with `go build -o ./vergo ./cmd/vergo`.
For a project of your own, start with the [module guide](modules.md). The [command list](commands.md) covers the whole CLI.

[Profiles](#choose-a-profile) · [Value methods](#verify-a-value-method) · [State machines](#verify-a-multi-method-state-machine) · [Loops](#verify-a-loop) · [Slices](#verify-standard-library-slices) · [Sorting](#verify-public-slicessort) · [Search](#verify-standard-library-binary-search)

## What contracts can say

These examples use contracts and proofs written in Lean.

| Engineering question | Example | What the proof covers |
| --- | --- | --- |
| Can a rejected request change quota? | [Quota.Take](../testdata/module) | Rejection preserves state. Success deducts exactly the request. |
| Can a sequence of operations lose capacity? | [Reservation state machine](../examples/reservation) | Across every finite sequence of reserve, commit, release and cancel, the three buckets still sum to the original capacity. |
| What happens with duplicate keys? | [Binary search](history/early/ordered.md) | For sorted `uint64` inputs, search returns the earliest insertion point and reports membership correctly. |
| Can a sort silently drop a duplicate? | [Slice sorting](history/early/mutation.md#sorting-replay) | Under the documented size bound, the result is sorted and preserves the count of each value. |
| Can a mixed flag pass as a valid page? | [bbolt page headers](history/milestones/milestone-7-results.md) | For a stable, non-nil page, the classifier accepts exactly four values. It rejects combinations like `0x03`. |
| Can an increment corrupt another field? | [bbolt header updates](history/milestones/milestone-8-results.md) | The sequence wraps at 64 bits and the bucket root stays unchanged under exclusive access to a non-nil receiver. |
| Can replacing the root change the freelist decision? | [bbolt metadata](history/milestones/milestone-9-results.md) | Root replacement preserves the freelist ID. Only the all-ones ID makes the metadata predicate return false. |
| Can the verifier report success on an incomplete run? | [Vergo’s own checks](#check-vergo-itself) | The acceptance decision requires a positive check count, matching totals and zero failures. The counting logic has separate tests. |

Vergo supports a subset of Go. Value methods, direct helper calls and small records are good starting points. Vergo also supports [read-only pointer methods](modules.md#read-only-pointer-methods) on [nested value records](history/milestones/milestone-31.md) with a stable, non-nil receiver. Direct scalar helpers can [compose with typed loops, conditional maps and pointer snapshots](history/milestones/milestone-24.md). [Interface dispatch](history/milestones/milestone-21.md) is limited to closed sets of supported types. Selected loops and slice algorithms have [specialized profiles](#choose-a-profile).

## Check one function against a contract

```go
func FitsWrap(capacity, used, requested uint64) bool {
    return used+requested <= capacity
}
```

With 90 units in use and a capacity of 100, a request for 10 fits and a request for 11 fails. Both tests pass. Now request the largest possible `uint64`. The sum wraps to **89**, and the check admits the request.

The rule we want is simple. A request should succeed exactly when the **actual total**, before any wraparound, fits. Write that rule once as a [contract](../examples/scalars/Fits.json) and use it to check a [different implementation](../examples/scalars/scalars.go).

```go
func Fits(capacity, used, requested uint64) bool {
    return used <= capacity && requested <= capacity-used
}
```

The first comparison makes subtraction safe. The second compares the request with the space left. The [proof](../examples/scalars/Fits.proof) covers every combination of the three `uint64` inputs, including cases where usage already exceeds capacity.

Run these commands from the repository root.

```sh
./vergo witness -pkg ./examples/scalars -func FitsWrap \
  -contract examples/scalars/Fits.json -input 100,90,18446744073709551615

./vergo check -pkg ./examples/scalars -func Fits \
  -contract examples/scalars/Fits.json -proof examples/scalars/Fits.proof
```

- **`model_refuted`** means Lean confirmed that the input you supplied violates the contract. A successful `witness` exits zero.
- **`model_proved`** means Lean checked the proof for the corrected model across the contract’s entire input range.

A failed proof leaves the question open. The code might be wrong, the contract might omit an assumption, or the proof might need work.

## Verify a read-only pointer method

The [bbolt benchmark](history/research/m7/README.md) checks that `Page.IsValidPage` accepts exactly four flag values. Its proof covers every combination of header fields for a non-nil receiver whose contents stay stable during the call. Try `vergo explain page-valid` and `vergo verify page-valid` in the [benchmark checkout](https://github.com/nickethier/bbolt/tree/vergo/page-headers). See the [supported method subset](modules.md#read-only-pointer-methods) and [experiment results](history/milestones/milestone-7-results.md).

## Verify signed predicates

Vergo models comparisons over Go `int`, `int32` (including `rune`) and `int64`, with value-preserving signed conversions. Try the installed Unicode scalar check from the repository root.

```sh
go run ./cmd/vergo check -pkg unicode/utf8 -func ValidRune -profile auto \
  -contract stdlib/unicode/utf8/ValidRune.lean -proof stdlib/unicode/utf8/ValidRuneProof.lean
```

The [signed module](../testdata/signed) checks the same decision in a free function, a method, a cross-package call and a tuple. See [binder domains](modules.md#signed-inputs-and-rendering-evidence) and the [Milestone 6 results](history/milestones/milestone-6-results.md) for the operation limits and negative tests.

## Check Vergo itself

From this repository's root, run `go run ./cmd/vergo verify`. The [root manifest](../vergo.yaml) runs two properties on linux/amd64 and linux/386. The [verification script](../scripts/verify.sh) runs these checks alongside the Go suite.

- [Boolean encoding](../verify/evaluator-bool/Contract.lean) requires the evaluator's word to be 0 or 1 and its nonzero test to recover the input Boolean.
- [Report acceptance](../verify/matrix/Contract.lean) requires a positive number of checks, identical required, completed and passed counts, and zero failures. The property covers the decision given those counts. The runner tests separately exercise how it computes them.

These are local properties of generated models. The translator, Lean integration and input fingerprints remain part of the [trust boundary](architecture.md). To check changes to the CLI with an independent binary, build Vergo from a previously reviewed revision in a separate checkout and run that binary's `verify` command here. Use the same binary for `status` because its digest is part of each receipt.

## Inspect proof obligations

```sh
go run ./cmd/vergo obligations -pkg slices -func Equal -profile scan -spec equal > equal.json
```

The packet contains source locations, path conditions, stable site IDs and the generated Lean modules. The two reads in `slices.Equal` share an index. The loop guard bounds it against the first slice. Safety of the second read also needs the earlier length comparison. See [proof guidance](contributor/obligations.md) and the [24-session Sol pilot](history/research/m3/README.md).

## Check a standalone Lean proof

With Go 1.26.12 and Lean 4.22.0 on PATH, run

```sh
go run ./cmd/vergo check -pkg ./examples/scalars -func Quot \
  -contract examples/scalars/Quot.lean -proof examples/scalars/QuotProof.lean
```

The [contract](../examples/scalars/Quot.lean) specifies both successful division and division by zero. The [proof](../examples/scalars/QuotProof.lean) imports Contract and uses a private helper lemma. Vergo [wraps the contract and proof in separate namespaces](architecture.md#module-boundaries). The audit checks `Proof.proved` against `Contract.Contract` and inspects its transitive axioms. Existing JSON contracts and tactic fragments still work.

## Verify a value method

[State.Step](../examples/records/state.go) calls a policy method and updates a copy of its receiver. The proof checks each decision and [proves quota conservation over every finite request sequence](modules.md), including counter wraparound.

```sh
./vergo emit -profile auto -pkg ./examples/records -func State.Step
./vergo check -profile auto -pkg ./examples/records -func State.Step \
  -contract examples/records/Step.lean -proof examples/records/StepProof.lean
```

Vergo generates a Lean structure for each supported Go struct in the call graph. See [field types, receiver conventions and limits](modules.md).

## Verify a multi-method state machine

The [reservation example](../examples/reservation) checks every finite sequence of four methods. Lean proves that each request reports the correct outcome, rejected requests leave state unchanged and the three capacity buckets always sum to the original capacity.

```sh
./vergo check -pkg ./examples/reservation \
  -machine State.Reserve,State.Commit,State.Release,State.Cancel \
  -contract examples/reservation/Contract.lean -proof examples/reservation/Proof.lean
```

See [machine verification](modules.md) for the feature plan, generated interface and proof boundaries.

## Verify a standard-library CIDR operation

The [standard-library records milestone](history/early/stdlib-records.md) covers 19 entry points in `net/netip` and `image`. This example proves that two prefixes overlap exactly when they admit a common address under the documented representation assumptions.

```sh
./vergo check -pkg net/netip -profile auto -func Prefix.Overlaps \
  -contract stdlib/net/netip/Overlaps.lean -proof stdlib/net/netip/OverlapsProof.lean
```

## Verify a loop

The repository includes a toolchain pin for elan. From the repository root run

```sh
go build -o ./vergo ./cmd/vergo
./vergo validate -profile auto -pkg ./examples/sum -func Sum8
./vergo check -profile auto -pkg ./examples/sum -func Sum8 \
  -contract examples/sum/Sum8.lean -proof examples/sum/Sum8Proof.lean
```

The [contract](../examples/sum/Sum8.lean) defines the mathematical prefix sum independently of the Go loop. It requires a successful return and checks the result modulo 256. The first result is `translation_validated`. The second is `model_proved`. [Sum8](../examples/sum/sum.go) adds the integers from zero through n−1. The [proof](../examples/sum/Sum8Proof.lean) covers all 256 byte inputs and includes termination. At n=24, the mathematical sum is 276 and the byte result is 20.

To see the distinction, validate a deliberately incorrect loop. Its translation is faithful even though it drops the final addition.

```sh
./vergo validate -profile auto \
  -pkg ./internal/core/testdata/bytecases -func DropLast
```

At n=2 this function returns zero instead of one. Applying the Sum8 proof to it fails. A failed proof alone is inconclusive.

## Verify standard-library slices

Vergo reads the installed Go source. The `scan` profile specializes slice elements to uint64. Select a contract independently of the function name with `-spec`. Run these checks after the build above.

```sh
./vergo validate -profile scan -pkg slices -func Index
./vergo check -profile scan -pkg slices -func Equal -spec equal -proof stdlib/slices/Equal.proof
./vergo check -profile scan -pkg slices -func Index -spec index -proof stdlib/slices/Index.proof
./vergo check -profile scan -pkg slices -func Contains -spec contains -proof stdlib/slices/Contains.proof -helper-proof stdlib/slices/Index.proof
./vergo check -profile scan -pkg slices -func Min -spec min -proof stdlib/slices/Min.proof
./vergo check -profile scan -pkg slices -func Max -spec max -proof stdlib/slices/Max.proof
```

For `[9, 3, 9]` and key 9, the Index contract requires position 0. Contains uses that checked first-match result to prove membership. For an empty slice, Index returns −1, Contains returns false and Min and Max panic. The [milestone report](history/early/scans.md) describes the proofs, unsupported cases and compiler freeze for Max.

## Verify in-place reversal

```sh
./vergo check -profile mutable -spec reverse -pkg slices -func Reverse \
  -proof stdlib/slices/Reverse.proof
./vergo check -profile mutable -spec reverse-range -pkg slices -func reverseRangeOrdered \
  -proof stdlib/slices/ReverseRange.proof
```

The [proof](../stdlib/slices/Reverse.proof) covers the installed Go function specialized to uint64. For every valid window of a representable backing array, it establishes successful return, exact reversal, unchanged length and identical contents on both sides. The [second proof](../stdlib/slices/ReverseRange.proof) checks the private sorting helper directly with signed bounds and the entire slice. It also proves permutation, including duplicate counts. See [mutable slice semantics and limits](history/early/mutation.md).

## Verify insertion sort on a subrange

```sh
./vergo check -profile mutable -spec insertion -pkg slices -func insertionSortOrdered \
  -helper-proof stdlib/cmp/Less.proof -proof stdlib/slices/InsertionSort.proof
```

Vergo extracts the private helper in the installed Go standard library and its call to `cmp.Less`. The [proof](../stdlib/slices/InsertionSort.proof) establishes successful completion, a sorted window, preservation of multiplicities and unchanged contents outside the window. The [contract](../internal/contracts/insertion.lean) requires valid bounds, a representable slice length and a representable initial index `lo+1`.

## Verify partial insertion sort

```sh
./vergo check -profile mutable -spec partial-insertion -pkg slices -func partialInsertionSortOrdered \
  -helper-proof stdlib/cmp/Less.proof -proof stdlib/slices/PartialInsertion.proof
```

The [proof](../stdlib/slices/PartialInsertion.proof) assumes a valid nonempty window. If the window starts after index zero, the preceding value must be a lower bound for the window. A true result guarantees sortedness. Both outcomes preserve the lower bound, multiplicities and exterior elements. A false result can leave a fully sorted window after the fifth repair. See the [contract and counterexamples](history/early/mutation.md#partial-insertion-sort).

## Verify the equal-pivot partition

```sh
./vergo check -profile mutable -spec partition-equal -pkg slices -func partitionEqualOrdered \
  -helper-proof stdlib/cmp/Less.proof -proof stdlib/slices/PartitionEqual.proof
```

For a valid nonempty window with a minimum pivot, the [proof](../stdlib/slices/PartitionEqual.proof) checks both the returned split and the updated slice. The first region is nonempty and contains only copies of the original pivot. Every remaining value in the window is strictly greater. The whole slice remains a permutation with an unchanged exterior. See [why the pivot assumption matters](history/early/mutation.md#equal-pivot-partition).

## Verify the ordinary partition

```sh
./vergo check -profile mutable -spec partition -pkg slices -func partitionOrdered \
  -helper-proof stdlib/cmp/Less.proof -proof stdlib/slices/Partition.proof
```

Choose any pivot inside a valid nonempty window. The [proof](../stdlib/slices/Partition.proof) places the pivot between strictly smaller values on the left and greater-or-equal values on the right, preserving multiplicities and the exterior. It also characterizes `alreadyPartitioned`. For example, on `[1,0]` with pivot index 0, the flag is true and the output is `[0,1]`. The initial scans crossed without an interior swap, but final pivot placement still changed the slice.

## Verify public `slices.Sort`

[Replay the sorting proofs](history/early/mutation.md#sorting-replay) against installed Go 1.26.12 on linux/386 and linux/amd64. The public proof checks termination and a sorted permutation for `slices.Sort[[]uint64, uint64]` under `2 * xs.length < Target.intLimit`, which holds for every allocatable slice of eight-byte elements on these targets. See the [proofs about Go's own library](../stdlib/README.md).

## Verify standard-library binary search

The `ordered` profile loads the installed `slices.BinarySearch` and its actual `cmp.Less` dependency. The first command checks translation. The second also proves the midpoint identity, the earliest insertion position and the membership flag on sorted uint64 input.

```sh
./vergo validate -profile ordered -spec binary -pkg slices -func BinarySearch
./vergo check -profile ordered -spec binary -pkg slices -func BinarySearch \
  -proof stdlib/slices/BinarySearch.proof -helper-proof stdlib/cmp/Less.proof
```

Searching for 3 in `[1, 3, 3, 9]` must return `(1, true)`. Searching for 10 must return `(4, false)` without reading position 4. The [ordered verification report](history/early/ordered.md) includes the other five standard-library checks, supported SSA forms and negative controls.

## Verify binary search and its helper

```sh
./vergo validate -profile lower-bound -pkg ./examples/search -func LowerBound
./vergo check -profile lower-bound -pkg ./examples/search \
  -func LowerBound -proof examples/search/LowerBound.proof
./vergo check -profile lower-bound -pkg ./examples/search \
  -func LowerBoundHelper -proof examples/search/LowerBoundHelper.proof \
  -helper-proof examples/search/Midpoint.proof
```

Both versions return the first index whose value is at least the key, or the slice length. For `[1, 3, 3, 9]` and key `3` the result is **1**. The [second version](../examples/search/helper.go) calls a pure midpoint helper. Vergo extracts its body, checks a midpoint lemma and uses the lemma in the caller proof. A missing helper proof blocks the check.

## Catch an overflow

```sh
./vergo check -pkg ./examples/scalars -func Fits \
  -contract examples/scalars/Fits.json -proof examples/scalars/Fits.proof
./vergo witness -pkg ./examples/scalars -func FitsWrap \
  -contract examples/scalars/Fits.json -input 100,90,18446744073709551615
```

The second command returns `model_refuted`. The machine sum wraps to 89 and passes a capacity check against 100. Lean verifies that the mathematical sum exceeds capacity.

## Prove a function with a custom interface

The [Join example](../examples/automatic/join.go) composes two helpers and returns three uint64 values. Vergo derives a `BitVec 64` interface for this graph. The [contract](../examples/automatic/Join.lean) covers every input, including wrapping addition and subtraction.

```sh
./vergo emit -profile auto -pkg ./examples/automatic -func Join
./vergo check -profile auto -pkg ./examples/automatic -func Join \
  -contract examples/automatic/Join.lean -proof examples/automatic/JoinProof.lean
```

Review the generated types and [domain restrictions](guarantees.md#limits) before writing a contract. In particular, index helpers represented by `Nat` require nonnegative, representable inputs.

**Migrating helper proofs.** Generated helper namespaces now follow IR call indices. Replace names such as `Child`, `Mid` and `Cmp` with the corresponding `Callee0`, `Callee1`, etc. Check `emit` for the order in each caller. The bundled proofs use the new names.

## Choose a profile

| Profile | Go domain | Contract | Additional command |
|---|---|---|---|
| `scalar` (default) | Acyclic uint64 and bool functions | Lean module or [JSON](../examples/scalars) over the outcome | `witness` checks a supplied counterexample |
| `auto` | Supported typed IR graphs | Custom Lean module over the generated interface | Use `emit` to inspect the signature |
| `byte-loop` | Single loop with uint8 state and a 256-visit bound | [Lean module](../examples/sum/Sum8.lean) or JSON over a successful return | `validate` checks translation alone |
| `mutable` | One writable uint64 slice with signed indices | `-spec reverse`, `reverse-range`, `insertion`, `partial-insertion`, `partition-equal`, `partition`, `sift-down`, `heap-sort`, `break-patterns`, `pdqsort` or `sort` | [Bind the relevant helper proofs](history/early/mutation.md#sorting-replay) |
| `scan` | Read-only uint64 slice loops and a direct index caller | `-spec equal\|index\|contains\|min\|max` | `validate` checks translation alone |
| `slice-index` | Compatibility alias for the scan profile | First match or −1 | Implies `-spec index` for check and emit |
| `ordered` | Comparators, signed scans, binary search and 64-bit word operations | [Six specifications](history/early/ordered.md) | Pass `-spec` for every action |
| `lower-bound` | Two indices over a read-only uint64 slice, optional midpoint helper | Built-in sorted partition and successful return | Use `-helper-proof` for a composed call |
| `move` | Two-field uint64 value transfer | Exact decision, resulting pool and conservation | [Single-step example](../examples/move) |
| `sequence` | Two transfers with tuple results | Ending pool, both flags and conservation | Requires the transferred step's proof |

All profiles support `extract` for JSON IR, `emit` for Lean source and `check` for checking proof modules or tactic fragments. Read both action and status in automation. A successfully verified counterexample exits zero. Unsupported inputs and unresolved checks exit nonzero.

## Trust and replay

Agreement starts at the quoted Lean program. Extraction, specialization, normalization, quotation, shared rendering logic and interpreter semantics remain trusted. See the [trust boundary and current limitations](architecture.md#what-lean-checks). Vergo does not certify compiled binaries. Review contracts and proof inputs as executable code and use a stable checkout.

Run `sh scripts/verify.sh` to require Lean, verify dependencies, run vet and rerun tests without cached results. Plain `go test ./...` skips Lean-backed tests when the prover is absent.

[Original research plan](../research/Go-Lean-research-plan.md) · [Prototype reports](../research/results)
