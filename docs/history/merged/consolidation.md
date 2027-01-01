# Consolidation checkpoint
Historical, not current behavior.

The standard-library proofs use the same [SSA loader](../../../internal/core/load.go), [typed IR](../../../internal/core/ir.go), [Go evaluator](../../../internal/core/eval.go) and [Lean interpreter](../../../internal/core/Interpreter.lean). The scalar, byte-loop and lower-bound examples use that pipeline too. The previous eight frontend packages and their template IRs have been retired.

## What the compiler shares

A program records the target word width, argument and result types, typed loop slots, entry tree, optional step tree and direct callees. Each branch has two subtrees. Leaves return values, panic, jump to a shared continuation or transfer a complete vector of new slot values simultaneously. Checks attached to a node retain partial operations such as reads and division even if their results are discarded. A branch only evaluates checks on the selected path.

The loader follows SSA edges and resolves phi operands using the incoming predecessor. It normalizes Go range increments and specializes supported generic functions using explicit or forwarded arguments. The historical defaults are uint64 or the pair of []uint64 and uint64. Calls reference the actual loaded SSA body, including imported helpers. [A mixed fixture](../../../internal/core/load_test.go) combines a range, multiple accumulators, a cross-package comparison, word arithmetic and a tuple result in one extraction.

The [validator](../../../internal/core/validate.go) checks types, slot scope, call signatures, control shape, size limits and [check dominance](../../../internal/core/effects.go). Calls and mutable stores carry consecutive site IDs in entry, then step, visiting the true branch first. IDs start at zero per function. They survive JSON replay even though expression pointer sharing does not. The [renderer](../../../internal/core/render.go) additionally checks whether a proof interface exists.

### Shared control flow

[Join lowering](../../../internal/core/joins.go) uses the loop planner's post-phi liveness analysis. For scalar entry functions with branches, conversions and arithmetic, each non-header merge gets a typed block. One edge evaluates all incoming phi operands against the same predecessor snapshot. The jump passes these values and other live definitions to the block. Function inputs stay in scope. Loop slots and earlier block parameters must cross the edge explicitly. Checks on discarded operations remain in their original control region.

A jump uses a one-based index into `Program.Blocks`. A block may only target an earlier block. Validation checks the argument vector, parameter scope, reachability and local check dominance. The evaluator consumes fuel only at a loop header transition. Compilation and validation have separate resource limits. Both Lean emitters define each body once, and the [agreement proof](../../../internal/core/join_render.go) uses the direct successors' lemmas.

The [regression](../../../internal/core/joins_test.go) compares native Go, fresh and restored IR, and both Lean paths. These measurements use consecutive integer diamonds in [D12 and D24](../../../internal/core/testdata/joins/joins.go), Go 1.26.12 and 1.27.5. Instructions count expression occurrences in the wire representation. Lean sizes include the interpreter and certificates.

| Function | Control nodes | Instructions | Shared blocks | JSON bytes | Lean bytes (386 / amd64) |
| --- | ---: | ---: | ---: | ---: | ---: |
| D12 | 37 | 61 | 12 | 3,960 | 8,723 / 8,732 |
| D24 | 73 | 121 | 24 | 7,716 | 14,591 / 14,600 |

Calls, mutation, non-scalar boundaries and legacy loop layouts retain their existing paths. Those paths can still duplicate joins. Passing object identity, memory versions and failure state through the same edges requires explicit support before those restrictions can be lifted.

### Typed call frames and visits

[Callable resolution](../../../internal/core/closure.go) pairs a concrete SSA instance with its origin, type substitution and ordered captures. The caller binds the environment as ordinary typed inputs. Direct calls and callback instances use the same callee table and result convention. A specialized higher-order helper keeps its bound code separate from other uses of the same declaration.

[Execution](../../../internal/core/eval.go) keeps the original call graph. Each invocation has private slots, local effects and a result site in its caller. A fault unwinds through those sites. Explicit-fuel calls share the remaining visits, including the final return test. Entering or returning from a forwarding wrapper costs zero. Historical scan and sorting adapters retain independent input-dependent budgets. The standalone byte-loop contract retains its fixed bound. A byte loop composed into another frame uses explicit fuel.

The [Lean projection](../../../internal/core/loop_call.go) handles a forwarding return or one static call in a typed loop step. A wrapper can apply a pure expression to the result of a single-exit loop. Only a normal return evaluates that expression, without consuming another visit. A suspended caller keeps its slots while the scalar helper runs. The helper must enter its loop unconditionally and have one normal return site. The last inner visit resumes the caller, with checked operations preserved on their original sides of the call. Both the original graph and the projected driver must validate. With several such calls, or deeper ones, every call gets [its own fuel](../milestones/milestone-70.md) instead. Unrepresentable cross-visit values and mutable shared frames fail closed.

The root agreement covers the projected driver. The audit also checks every separately emitted callee, including callbacks within the driver. Both Lean paths share frame projection, so agreement alone cannot catch an incorrect projection. The [frame oracle](../../../internal/core/call_frames_test.go) compares native Go with original and JSON-restored frames and both Lean paths at zero, short, exact and excess budgets. The Go observer additionally checks fault-site identity and call order.

### Storage helpers and saved slice windows

A storage helper uses the [same callable resolution](../../../internal/core/closure.go)
as an ordinary call. The frontend checks each argument against the concrete
signature and lowers the origin body with that substitution. A slice formal
retains its caller's root and permissions. One static call in a single-block
wrapper can transfer the final result directly or resume the caller at each
normal return. Branches and calls consume no extra loop visits. Recursive
storage calls and nested helper chains are outside this lowering.

The [Go evaluator](../../../internal/core/slice_window.go) uses one view for typed
collection reads, indexed writes and private storage. Ordinary sequences
expose only their length. Storage additionally tracks the backing origin,
absolute offset and accessible spare cells. A write creates a new snapshot
and refreshes live views of that root. Earlier scalar loads and overlapping
copy sources keep the old snapshot. A borrowed input never becomes writable
as a consequence of passing it through a helper.

When a later write depends on an append, the [lowering](../../../internal/core/storage_append.go)
splits the continuation on the requested length and the destination capacity.
Reuse updates the existing root at the destination offset. Growth creates a
distinct root, with the capacity supplied by the growth policy. Each branch
binds the returned view before subsequent accesses. An observer-only path
can use the smaller `observe` expression. The split applies to writes in the
remaining block or resumed caller. Unresolved observers expire on further
writes. A loop can carry one owned accumulator and borrowed windows.

[Storage.lean](../../../internal/core/Storage.lean) proves the capacity, spare and
offset equations for both outcomes. A growth policy returns surplus cells.
`ValidGrowth` requires the requested length plus that surplus to fit the
target signed index range whenever growth is needed. Exact growth satisfies
the policy. The proof of `extend_representable` assumes the old window and
requested length fit too. It makes no claim about a particular allocator's
rounding. Nilness is recoverable from the borrowed origin and the caller's
nil flags via `Storage.isNil`. Empty private allocations are non-nil.

The [helper fixtures](../../../internal/core/testdata/helperviews/) exercise both
overlap directions, returned views, indexed stores, and a caller write after
a helper returns from either of two exits. The oracle checks native Go on
both Linux widths against loaded and restored IR and both Lean traversals.
A separate mutation suppresses only the executable Lean store and proves a
concrete disagreement with the interpreter.

### Historical IR and typed execution

[Wire tags](../../../internal/core/capabilities.go) select the historical calling convention. For a validated program, the [signature](../../../internal/core/signature.go) distinguishes ordinary values from receiver and slice borrows, identity tokens, snapshots, unwind cells and control fields, storage views and map-order witnesses. This projection drives parameter permissions, call planning and the separation of returned values from observable writes. The [operation view](../../../internal/core/operation.go) resolves operands and results by IR identity and target width. Ordinary integer behavior follows that domain. Historical adapter restrictions remain separate.

Both views refer to the same program. Neither is serialized or cached. Effects are [recomputed](../../../internal/core/summary.go) from the program and its callees. Validation rejects inconsistent edits. A well-formed edit can describe a *different* program, so checking source provenance still requires reloading the source. The [wire tests](../../../internal/core/capabilities_test.go) pin serialized bytes by digest for all eleven tags on 386 and amd64 and compare execution and effects before and after decoding.

## What Lean checks

The executable model exposes ordinary definitions such as step and run so proofs can use rewriting and induction. A second rendering quotes typed unary and binary applications, branches and results. The shared interpreter evaluates these expressions and drives transitions with a fuel budget. For a loop, Lean checks entry and step agreement and proves agreement at every fuel by induction before checking the public function. Acyclic functions have a direct agreement theorem.

The [executable generator](../../../internal/core/node.go) and [quotation generator](../../../internal/core/control_quote.go) each walk the control tree and construct guards, branch directions, calls and return values. Executable calls use the callee implementation. Quoted calls use its interpreter result. For a partial call, the caller can rewrite with the callee agreement theorem before splitting on its outcome. [Mutation tests](../../../internal/core/control_mutation_test.go) hold the quotation fixed while dropping a bounds guard, reversing a branch, changing a helper argument, swapping tuple components or changing a division guard.

Both paths still use the same normalized IR, type layout, callee numbering, wrapping-sum recognition, fuel policy and Lean primitives. The quotation embeds Lean functions. Agreement cannot detect a mistake shared by both paths. Go loading, specialization, normalization, representation choices, quotation, interpreter semantics, the contract and Lean environment remain trusted. The proof does not cover compiled machine code.

### Integer instruction pilot

See the [semantic path inventory](../reports/semantic-cleanup.md) for caller migrations, parity checks and before/after measurements.

For acyclic scalar leaves at any call depth using the direct or panic interface, [quotation](../../../internal/core/integer_instruction.go) selects closed instructions for conversion, addition, division, remainder and shifts. [Lean](../../../internal/core/Integer.lean) interprets the opcode over signed, unsigned or unsigned bit-vector domains. Operand and result widths come from validated operations. Signed shift counts and nonzero divisors are checked at their recorded fault sites even when the result is discarded. A bounded sum requires a static nonnegative upper bound below 2³¹. Lean proves the bounded and ordinary addition forms agree within the signed range.

The executable emitter is unchanged. It still uses the older proof-friendly arithmetic forms. Both paths depend on Go extraction, the IR type table, carrier selection, static range analysis and Lean's numeric primitives. Outside the pilot, including loop bodies, call sites and checked index proofs, quotation continues to use the existing arithmetic renderer.

The [matrix](../../../internal/core/integer_matrix_test.go) compares 533 observations per width from native Go with fresh and restored IR and both Lean paths. Restoring JSON must reproduce the model byte for byte. The [compatibility test](../../../internal/core/integer_instruction_test.go) proves agreement of the old and new quotations for every argument of each of the 55 affected roots per width. Eleven comparison roots provide controls. A changed frontend addition passes agreement but fails its native witness. Independent quotation mutations must elaborate, change the witness and fail the proof.

One local measurement with Go 1.26.12 and Lean 4.22.0 compared the same matrix at `b5c81d6` and with the pilot. The measured batch includes all 66 models, shared runtime, native probes and the agreement audit. Timing covers the Lean check only and varies with machine load. The separate compatibility proof is excluded from both measurements.

| Target | Previous bytes | Pilot bytes | Previous check | Pilot check |
|---|---:|---:|---:|---:|
| linux/386 | 197,964 | 204,529 | 13.68 s | 15.93 s |
| linux/amd64 | 207,548 | 213,837 | 14.46 s | 18.07 s |

Run `go test -count=1 -v ./internal/core -run '^TestIntegerMatrix$/(amd64|386)/^Lean$'` to repeat the measurement. The batch shares the interpreter once. Measure standalone model size and proof cost before expanding the instruction family.

## Selecting a Lean interface

[Interface selection](../../../internal/core/interface.go) inspects inputs, results, loop slots, operations and the direct call graph. Named specifications restrict compatible programs. The scalar profile additionally requests its legacy tagged outcome and numeric boolean arguments. Scan interfaces retain padding arguments and the integer encoding of successful boolean results to preserve existing proofs.

- All-uint64 tuple computations use `BitVec 64` through the word graph. Other uint64 values can use bounded `Nat`. Slice elements use `List Nat` with bounds supplied by the contract.
- Descending scans and signed comparator results use `Int`. Search positions and supported acyclic int-only index helpers use `Nat`. For the latter, restrict inputs to the nonnegative Go int range and prove successful return. For example, `int(uint(a+b) >> 1)` wraps the sum at target width before shifting. The [Pivot tests](../../../internal/core/automatic_test.go) include two maximum positive indices. Their average fits, even when the signed sum overflows.
- Total computations return values or products. Index helpers, byte loops and search use `Option`. Scan results distinguish panic, invalid execution and exhaustion. A proof of agreement alone allows unsuccessful outcomes.
- Direct callees use local IR indices. For example, `Callee0.Callee1` denotes the second callee of the first callee. Renaming a Go helper preserves this path when graph order stays fixed. Reordering calls can change the path.

Use `-profile auto` with a custom Lean contract to try a supported combination. Inspect `emit` for the exact signature. Auto checks the top-level contract and model agreement. It does not require a separately supplied contract proof for each helper. An interface can reject a valid core program. Acyclic code and single natural loops support selected direct nonrecursive calls. [Writable loops](../early/mutation.md) accept one slice, optional signed int parameters and pure scalar comparators. The [shared loop planner](../../../internal/core/loop_plan.go) handles a nested pair, two sequential scans followed by a nested pair, or four headers enclosed by one outer loop. It computes which SSA values must survive each header, including phi operands on incoming edges. It allocates up to two signed integer slots for the first two layouts and three for the last. Three loops, or five to eight, use a [general layout](../early/mutation.md#public-slicessortstablefunc) with up to 16 slots. General control flow, arbitrary generics and floating-point semantics remain open.

## Module boundaries

Each check runs Lean in a fresh directory with pinned toolchain and import path. The [project builder](../../../cmd/vergo/project.go) creates the following units.

| Module | Responsibility |
|---|---|
| Model | Generated implementation, quotation, agreement statements and proofs |
| Target | Independent machine-int bounds for the selected architecture |
| Partition and Ordinary | Swap lemmas, the two partition invariants and the initial scan condition. Ordinary imports Partition. |
| InsertionStep, InsertionFuel and PartialStep | Optional shared lemmas for adjacent swaps, invariants and loop progress |
| Contract | Reviewed [standalone propositions](../../../internal/contracts) and any helper contract |
| HelperProof | Optional proof of the actual callee's contract in its namespace |
| Proof | User lemmas and the theorem named proved |
| Audit | Verifier-owned theorem combining agreement, the contract and applicable helper obligations |

Vergo wraps contract declarations in `namespace Contract` and proof declarations in `namespace Proof`. Model names remain at the root for compatibility. Audit checks `Proof.proved` against `Contract.Contract`. A helper gets its own nested namespaces, such as `Callee0.Proof.proved` and `Callee0.Contract.Contract`. The shorter alias `Callee0.proved` remains available to callers. Write proof files without the outer namespace wrapper. Qualify a shadowed model declaration with `_root_`.

The [target generator](../../../internal/contracts/source.go) emits `Target.lean` without importing Model. Contracts that need Go int bounds import Target and use `n < Target.intLimit` or `n ≤ Target.maxInt`. The exclusive limit is 2³¹ on 386 and 2⁶³ on amd64. Fixed-width words keep their original width on both targets. The same contract source is compiled on both architectures. Record `int_bits` and `module_sha256.Target` alongside `contract_sha256` when comparing results. Translation-only validation skips the contract and target modules.

The final module imports the earlier declarations, checks the required theorem types and prints the transitive axioms of checked. Only propext, Classical.choice and Quot.sound are permitted. An unrelated theorem, a dependency on sorryAx or a forged diagnostic from a proof file cannot satisfy this audit. Lean modules can execute code with the user's permissions. Review sources and isolate untrusted agents outside this process.

A complete proof imports Contract and defines theorem proved of type Contract. Comments and private lemmas are ordinary Lean syntax. Existing tactic fragments remain supported. Scalar and byte-loop checks can take a .lean file defining Contract after importing Model, or a legacy JSON postcondition. With a custom module, the reviewer is responsible for binding the intended implementation and specifying the input domain. Scalar witness generation requires JSON.

The proof file hash covers the original bytes. The Proof module hash includes generated imports and namespace wrappers. Evidence includes hashes of individual modules as well as the source manifest, IR, model, certificate, contract and proof. The older translation labels remain for CLI compatibility. The emit action flattens modules for inspection. Use check to enforce module boundaries.

## Regression gate

Run `sh scripts/verify.sh` from the repository root with Go 1.26.12 and Lean 4.22.0. The script requires Lean and runs vet, the [proofs about Go's own library](../../../stdlib/README.md) and the uncached Go tests. The standard-library matrix covers 42 entry points on each width. Nine record proofs cover 19 of them, including multi-method traces. [Replay public Sort](../early/mutation.md#sorting-replay) to check its contract and all transitive bindings.

| Proof group | linux/amd64 | linux/386 |
|---|---:|---:|
| [net/netip and image](../early/stdlib-records.md) | 19 | 19 |
| [Sort, pdqsortOrdered, siftDownOrdered, heapSortOrdered, choosePivotOrdered, breakPatternsOrdered](../early/mutation.md#sorting-replay) | 6 | 6 |
| [partialInsertionSortOrdered](../../../cmd/vergo/partial_insertion_test.go) | 1 | 1 |
| [partitionOrdered](../../../cmd/vergo/partition_test.go) | 1 | 1 |
| [partitionEqualOrdered](../../../cmd/vergo/partition_equal_test.go) | 1 | 1 |
| [insertionSortOrdered](../../../cmd/vergo/insertion_test.go) | 1 | 1 |
| [Reverse and reverseRangeOrdered](../../../cmd/vergo/mutable_test.go) | 2 | 2 |
| [Equal, Index, Contains, Min, Max](../../../cmd/vergo/slice_test.go) | 5 | 5 |
| [Less, Compare, IsSorted, slices.Compare, Add64, BinarySearch](../../../cmd/vergo/ordered_test.go) | 6 | 6 |

The 386 checks select 32-bit Go sources and type sizes. The public sort, PDQSort, pivot, pattern-breaking and heap tests execute both Linux target binaries. On hosts without 386 execution support, put a compatible runner such as QEMU i386 on PATH under the name `go_linux_386_exec`. The [Go differential tests](../../../internal/core/eval_test.go) use host-native oracles on width-independent observations. Separate [Lean examples](../../../internal/core/lean_test.go) check concrete outputs against Go. [Mutation tests](../../../internal/core/agreement_test.go) change a well-typed model while holding its quotation fixed. Caller tests also edit source and helper bodies while holding algorithm proofs fixed.

The supplied proofs needed small adaptations to the new guard order, helper namespaces and explicit branch structure. In particular, BinarySearch discharges the final duplicate bounds checks and specializes the NaN predicate, and IsSorted proves signed decrement safety. Earlier milestone timing tables measured the old single-file pipeline. Measure fresh module compilation separately before using those numbers as an agent experiment baseline.

## Replay cost

Before the Target module and namespace changes, one sequential linux/amd64 run with a prebuilt CLI took 21.18 seconds in total, with a median of 1.87 seconds per check. Each invocation included extraction, build evidence, fresh module compilation, proof checking and audit. The Go cache was warm and the regression suites had finished. These wall times are a single local measurement. They do not isolate tactic time or establish a performance threshold.

| Target | Seconds |
|---|---:|
| slices.Equal | 2.06 |
| slices.Index | 1.84 |
| slices.Contains | 2.1 |
| slices.Min | 1.74 |
| slices.Max | 1.86 |
| cmp.Less | 1.17 |
| cmp.Compare | 1.31 |
| slices.IsSorted | 2.41 |
| slices.Compare | 2.38 |
| math/bits.Add64 | 1.87 |
| slices.BinarySearch | 2.44 |
