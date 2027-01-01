# Vergo roadmap history (Milestones 1–44)
Historical, not current behavior.

**Archived plan.** This is the roadmap as it stood on 2026-12-16, after Milestone 44 merged. It keeps the original acceptance targets for each milestone. For current status and open work, see the [roadmap](../roadmap.md).

**Milestones 1–23 implemented.** [Milestone 23 semantic consolidation](milestones/milestone-23.md) · [Milestone 22 panic, defer and recovery](milestones/milestone-22.md) · [Milestone 21 interfaces and dispatch](milestones/milestone-21.md) · [Milestone 20 function values and closures](milestones/milestone-20.md) · [Milestone 19 generic specialization](milestones/milestone-19.md) · [Milestone 18 maps](milestones/milestone-18.md) · [Milestone 17 slice backing storage](milestones/milestone-17.md) · [Milestone 16 memory identity](milestones/milestone-16.md) · [Milestone 15 strings and UTF-8](milestones/milestone-15.md) · [Milestone 14 typed collections](milestones/milestone-14.md) · [Milestone 13 general control flow](milestones/milestone-13.md) · [Milestone 12 conditional mutation](milestones/milestone-12.md) · [Milestone 11 plan](milestones/milestone-11.md) · [Milestone 10 plan](milestones/milestone-10.md) · [Milestone 9 results](milestones/milestone-9-results.md) · [Milestone 8 results](milestones/milestone-8-results.md) · [Milestone 7 results](milestones/milestone-7-results.md) · [Milestone 6 results](milestones/milestone-6-results.md). The [read-only slice](early/scans.md), [ordered search](early/ordered.md) and [mutation](early/mutation.md) reports cover 23 standard-library functions on linux/386 and linux/amd64. The [Milestone 3 pilot](research/m3/README.md) compared 24 fresh Sol sessions on frozen models and contracts. The separate [standard-library records milestone](early/stdlib-records.md) adds nineteen entry points in net/netip and image, including proofs of CIDR membership and overlap.

The goal is for an agent to take a Go function and a reviewed contract, identify the remaining proof obligations, supply Lean proofs and replay them after a source change.

## Baseline before Milestone 1

- [Scalar verification](phases/phase-1.md) checks acyclic Boolean and uint64 code and can verify concrete counterexamples.
- [Loop verification](phases/phase-2.md) covers byte loops, inline lower bound and a lower-bound caller with a separately proved midpoint helper.
- [The first standard-library proof](../../stdlib/slices/Index.proof) covers `slices.Index[[]uint64, uint64]` on 32-bit and 64-bit targets. The original frontend recognized a specific SSA shape. Milestone 1 retired that matcher. Inline slice and byte-loop certificates compare the generated Lean model with an interpreter for quoted IR. Extraction, specialization, normalization, quotation and interpreter semantics remain trusted. The helper path still trusts call lowering.

Use Go 1.26.12 and Lean 4.22.0 as the initial replay baseline. Start with uint64 elements, stable inputs and no concurrent writers. Record the exact specialization and target with each result. A proof for integers makes no claim about floating-point NaNs, arbitrary comparable types or compiled binaries.

## 1. Generalize read-only slices (complete)

Build in the order below. Keep the current CLI profiles working while moving semantics into shared typed operations. A new proof may add a contract, tactics and tests. Adding a function-name dispatch or a hand-written model for each target defeats this milestone.

| Order | Standard-library proof | Features to implement | Acceptance test |
|---|---|---|---|
| 1 | `slices.Equal` returns true exactly when lengths and corresponding elements agree. | Two independent slice arguments, per-slice length and read operations, branches before the loop, early Boolean returns. | Prove safety for unequal lengths, nil versus empty, overlapping views and a mismatch at the final index. Reject a comparison that reads both operands from the same slice. |
| 2 | Replay `slices.Index` through the new frontend. | Lower range phis, increments, branches and signed results from SSA. Preserve the distinction between a miss and failed execution. | Reuse the existing contract. Accept a renamed equivalent loop and a counted-loop variant. Remove the dedicated shape matcher once both paths agree on the regression corpus. |
| 3 | `slices.Contains` returns true iff the key occurs. | Resolve direct generic calls, bind a summary to its callee and type arguments, prove caller preconditions and propagate dependency changes. | Use the proved Index summary. Changing `>= 0` to `> 0` loses a match at index zero. Editing Index must invalidate the caller evidence. |
| 4 | `slices.Min` returns an element no greater than every input element, and panics on empty input. | Mixed int and uint64 loop state, guarded initial read, builtin min/max and an explicit panic outcome distinct from invalid execution or exhausted fuel. | Prove both input cases. A constant zero must fail on `[2, 3]` even though zero is a lower bound. |
| 5 | `slices.Max` returns a greatest member or panics on empty input. | Reuse the reduction semantics and prefix invariant lemmas. | Freeze the frontend before this attempt. Record any required compiler changes as gaps and rerun the milestone after fixes. |

**Exit criterion.** All five checks run from the selected Go installation on linux/386 and linux/amd64. Each check includes IR agreement and its algorithm contract. Verify the actual call in Contains, including the callee dependency. Retire the special Index extraction path. Publish a table of proof effort, unsupported operations and replay times.

## 2. Verify ordered search and machine arithmetic (complete)

The [ordered profile](early/ordered.md) verifies the following targets. The consolidation checkpoint below supersedes the original template lowerings.

| Proof target | Required capability | Property and regression case |
|---|---|---|
| `cmp.Less`, `cmp.Compare` | Specialize ordered helpers and discharge their NaN branches for uint64. | Prove strict order and the exact −1, 0, +1 comparison result. Include equal and maximum values. |
| `slices.IsSorted` | Descending loops and signed indices. | Prove equivalence to nondecreasing order. The empty slice starts at −1 and must perform no read. |
| `slices.Compare` | Two independent lengths, range values and calls returning signed values. | Prove lexicographic order. A proper prefix is smaller and the first unequal element decides. |
| `math/bits.Add64` | Tuple returns, bitwise operations, shifts and a bridge from machine words to mathematical integers. | For carry input 0 or 1, prove sum + 2⁶⁴ × carryOut = x + y + carryIn and carryOut is a bit. Test maximum operands. |
| `slices.BinarySearch` | Target-width wrapping addition, int/uint conversions, logical shift, short circuiting and an `(int, bool)` result. | For sorted input prove the first insertion position and exact membership flag. Test duplicates and insertion at the end. |

**Exit criterion.** Prove the midpoint expression `int(uint(i+j) >> 1)` for every representable ordered index pair, including signed overflow of the sum. Reuse the [partition invariant](../../examples/search/LowerBound.proof) and check the actual standard-library body. A changed tie comparison must fail on duplicates. A removed end guard must expose an invalid read. Track termination separately from logarithmic complexity.

## Consolidate before Milestone 3

The [shared compiler and module checker](merged/consolidation.md) replace the eight frontends and replay all eleven standard-library proofs on both widths. Keep this matrix and the differential and mutation tests as a gate for new features. The next experiment should measure the cost of rebuilding modules and separate that cost from proof repair time.

The [module checker](merged/consolidation.md#module-boundaries) isolates contract and proof names and supplies target bounds independently of the model. Freeze the contract source, target module and selected architecture for each trial. Compare source hashes separately from the generated wrappers.

## 3. Make proofs maintainable by agents (complete)

The [Equal packet](../contributor/obligations.md) exposes source-linked proof sites and structured Lean errors. Both arms solved 12/12 original tasks and 12/12 edited tasks. Structured guidance took 47 checks overall and raw diagnostics took 46. Keep the guidance available and defer automatic coordination. The [transfer example](../../examples/move/README.md) exercises both a value struct and a translated two-call Go driver.

The original experiment goals were

- Emit stable obligation IDs, Go source locations, local hypotheses and Lean diagnostics for bounds, invariants, progress, call preconditions and postconditions. Keep approved contracts and generated code outside the proof author's writable scope.
- Run the [planned 24 independent trials](research/findings.md) in fresh sessions with equal budgets. Compare raw diagnostics against named obligations plus a lemma library. Hide reference proofs. Measure checked completions, retries, elapsed time, cost and repairs after benign edits.
- Exercise the same machinery outside the standard library on the research Move example. Add structs and a translated Go sequence driver. Prove acceptance, rejection and conservation. Reject both an always-reject implementation and a destination overflow.

**Exit criterion.** Every accepted proof replays in a clean checkout with unchanged contracts and approved axioms. Publish failures alongside successes. Adopt the assisted workflow only if it improves completion or repair cost without accepting a seeded defect.

### Renderer checkpoint before Milestone 4 — complete

The [interface selection code](../../internal/core/interface.go) derives Lean representations from typed program and call graph information. The [automatic renderer tests](../../internal/core/automatic_test.go) cover wrapping midpoint arithmetic outside binary search and a tuple-returning helper on both target widths. The [CLI example](../../examples/automatic) exercises two callees, three return values and an external Lean contract without a new named specification.

The [quotation traversal](../../internal/core/control_quote.go) constructs guards, branches, calls and exits independently of the [executable traversal](../../internal/core/node.go). Five [executable mutations](../../internal/core/control_mutation_test.go) must fail agreement with the quotation held fixed. Retain native Go comparisons and the frozen agent replay when extending the [remaining shared assumptions](merged/consolidation.md#what-lean-checks) to mutable regions.

## 4. Introduce mutation, then sorting (complete)

The [first writable region](early/mutation.md) has explicit before/after contents and a checked frame for valid windows. Require a checked ownership or frame argument at call sites. Keep unknown effects, escaping references and unsupported aliasing closed until modeled. The [mutation experiments](research/results/E/report.md) explain why disjoint logical slices alone cannot justify append safety.

| Target | Feature and theorem | Gate |
|---|---|---|
| `slices.Reverse` (proved) | Simultaneous swaps, two moving indices and visible writes. Prove exact reversal, preserved length and unchanged memory outside the view. | Cover empty, odd, even and offset views. A sequential overwrite must fail. |
| `slices.reverseRangeOrdered` (proved) | Pass signed subrange arguments to a writable function. Reuse the reversal invariant with offset mirror positions. | Prove the helper directly on the full slice and check an unchanged exterior. |
| `slices.insertionSortOrdered` (proved) | [Nested-loop proof](../../stdlib/slices/InsertionSort.proof) with the actual comparator, a decreasing measure and a preserved exterior. | Keep both target widths, reversed comparator and broken header transfer in the gate. |
| `slices.partitionEqualOrdered` (proved) | [Minimum-pivot partition](early/mutation.md#equal-pivot-partition) with a split index, updated slice, permutation and frame. | Establish the predecessor bound on every path to the duplicate branch in pdqsortOrdered. |
| `slices.partitionOrdered` (proved) | [Ordinary partition](early/mutation.md#ordinary-partition) with arbitrary pivot, exact flag semantics, permutation and frame. | Preserve the two subranges' predecessor bounds across other helper calls and recursion. |
| `slices.partialInsertionSortOrdered` (proved) | [Four-header proof](early/mutation.md#partial-insertion-sort) with a bounded repair counter, sortedness on success, permutation and frame on either return. | At the call site establish the predecessor bound. Continue with the returned memory on false. |
| `slices.siftDownOrdered` (proved) | Restore the heap property under the starting root given valid child heaps. | Check signed child and offset arithmetic, including a zero-length heap. |
| `slices.heapSortOrdered` (proved) | Compose writable calls across heap construction and extraction. | Prove a sorted permutation with an exact exterior. |
| `slices.choosePivotOrdered` (proved) | Track the local swap counter across helper calls. | Return an in-range pivot and a valid hint; no slice writes. |
| `slices.breakPatternsOrdered` (proved) | Check the word conversions and index reduction. | Preserve length, permutation and the exterior. |
| `slices.pdqsortOrdered` (proved) | Prove the range theorem by induction on window width. | Compose helper frames and predecessor bounds through both recursion orders and the fallback. |
| `slices.Sort` (proved) | Check the `bits.Len` budget and apply the range theorem to the whole slice. | [Replay both widths](early/mutation.md#sorting-replay) with all helper bindings and reject a one-off start index. |

The [public theorem](../../stdlib/slices/Sort.proof) for `slices.Sort[[]uint64, uint64]` proves termination, nondecreasing order and preservation of multiplicities under `2 * xs.length < Target.intLimit`. This explicit signed-index bound, inherited from sift-down, holds for every allocatable slice of eight-byte elements on 32- and 64-bit Go. Stability, complexity, other element types and the machine-code backend remain outside the theorem.

## 5. Adopt Vergo in existing modules (complete)

The [module workflow](../modules.md) supports discovery, authoring, verification and evidence freshness. The [quota experiment](milestones/milestone-5-results.md) exercises a method and a machine. Vergo now checks its own Boolean encoding and report acceptance decision.

## 6. Generalize Lean rendering and signed predicates

The [rendering plan](../../internal/core/plan.go) supplies typed interfaces to model generation, authoring and evidence. The [Milestone 6 experiments](milestones/milestone-6-results.md) add `unicode/utf8.ValidRune` and `unicode/utf16.IsSurrogate`, bringing the standard-library total to 44. The [bbolt pilot](early/bbolt-pilot.md) identifies a next target in page classification using uint16 and read-only pointer receivers.

## 7. Prove bbolt page classification

The [Milestone 7 benchmark](milestones/milestone-7-results.md) covers all 20 renderable bbolt targets, including the original eight from the [plan](milestones/milestone-7.md). Read-only pointer methods and uint16 fields allow Vergo to prove that Page.IsValidPage accepts exactly four flags. [Replay the proofs and challenge cases](research/m7/README.md).

## 8. Prove bbolt header updates (complete)

[Milestone 8](milestones/milestone-8-results.md) proves 13 setters and InBucket.IncSequence, including preservation of the other fields. All 34 bbolt targets pass on both widths. Three additional theorems check what getters and classifiers observe after updates. [Replay the benchmark](research/m8/README.md).

## 9. Verify bbolt metadata updates (complete)

[Milestone 9](milestones/milestone-9-results.md) adds 20 Meta methods, bringing bbolt coverage to 54 targets and 108 checks across both widths. Three new theorems cover the freelist sentinel, root replacement and transaction ID wraparound. [Replay the metadata benchmark](research/m9/README.md).

## 10. Named slices and ordered writes (complete)

[Milestone 10](milestones/milestone-10.md) adds named uint64 slice receivers and straight-line writes. The [Vergo implementation](https://github.com/nickethier/vergo/tree/54d050ce60bcb0c6c5fb71bf5d21987d4177223c) and [bbolt benchmark](https://github.com/nickethier/bbolt/tree/114132b82d35d8eefcf733ddfb20cc4989bbbe95) passed the six Pgids checks and six composition checks across both widths. All 114 bbolt checks passed across both widths. The [Vergo regression workflow](https://github.com/nickethier/vergo/pull/7/checks) passed before merge. [Replay the targeted checks](research/m10/README.md).

## 11–22. Make supported Go features work together

A new operation should work wherever its operands, results and effects are already supported. For example, a checked slice load should work as a return value, a tuple component or an input to arithmetic. Each milestone should document the remaining restrictions, test equivalent code in unrelated packages and preserve earlier proofs. The examples below are proposed acceptance targets.

| Milestone | Capability | What should become verifiable |
|---|---|---|
| [11. Semantic composition](milestones/milestone-11.md) | Complete integer operations and derive function signatures from types and effects | Return an indexed value, compute a slice update and return the old value. Prove mixed-width arithmetic on both targets. |
| [12. Conditional mutation](milestones/milestone-12.md) | Merge record states across branches and combine receiver updates with explicit results | Prove Stats.Accumulate updates counters on both paths and takes the signed maximum depth. Prove Counter.IncIf returns the prior value. |
| [13. General control flow](milestones/milestone-13.md) | Derive loop state from control flow and live values | Handle independent and nested loops, early exits and multiple back edges. Separate termination from budget exhaustion. |
| [14. Typed collections](milestones/milestone-14.md) | Parameterize element semantics and add fixed arrays and byte slices | Verify direct byte loads and endian assembly in selected encoding/binary methods. Preserve array value copies. |
| [15. Strings and UTF-8](milestones/milestone-15.md) | Represent immutable bytes, indexing, slicing and decoding | Verify a string prefix check and UTF-8 decoding on malformed and truncated input. |
| [16. Memory identity](milestones/milestone-16.md) | Model pointer arguments, nil, aliasing and multiple objects | Prove Meta.Copy for distinct objects and self-copy. Specify nil behavior separately. |
| [17. Slice backing storage](milestones/milestone-17.md) | Model allocation, length, capacity, overlapping windows, copy and append | Prove Pgids.Merge, including ownership of returned storage and empty inputs. |
| [18. Maps](milestones/milestone-18.md) | Model key equality, lookup, updates, deletion, nil and shared identity | Prove a frequency counter and distinguish absent keys from stored zero values. Handle unspecified iteration order explicitly. |
| [19. Generic specialization](milestones/milestone-19.md) | Accept user-selected concrete instantiations, including several in one call graph | Reuse slices and maps algorithms across named types and widths with separate evidence per instantiation. |
| [20. Function values and closures](milestones/milestone-20.md) | Track callable values, captures and their effects | Verify comparator-driven sorting with a captured ordering parameter. |
| [21. Interfaces and dispatch](milestones/milestone-21.md) | Track dynamic types and values, initially over a closed set of implementations | Verify calls through sort.Interface and distinguish nil interfaces from typed nil values. |
| [22. Panic, defer and recovery](milestones/milestone-22.md) | Carry observable memory and panic values through unwinding | Verify deferred cleanup, recovery and named return updates after partial writes. |

**Dependencies.** Milestones 12 and 13 build on the result and effect rules from 11. Typed collections enable byte-oriented string work. Memory identity and typed collections meet in 17. Higher-order calls and interface dispatch depend on explicit call effects. Keep newly admitted writers safe on failure outside the explicit single-frame unwind model introduced in 22.

## 23. Semantic consolidation and compositional correctness

[Seven incremental changes](milestones/milestone-23.md) address mismatches between discovery, extraction, validation, evaluation and proof generation. The first regression combines a string read with signed addition at the target width. Native Go and both Lean paths wrap, while the old evaluator treats an unused slice parameter as a reason to reject overflow. Exercise equivalent programs under signature changes, specialization, helper calls and serialization before widening language support.

## 24. Compose memory, control flow and function calls

[Milestone 24](milestones/milestone-24.md) carries one scalar helper across conditional map writes, aliased record updates and typed loops. Verify that a helper observes the right memory version, runs only on the selected branch and leaves loop fuel accounting unchanged. Preserve call edges and check the entire helper graph on extraction, IR replay and proof evidence review.

The acceptance targets include nil and alias cases, wraparound, bounds panic and exact fuel, with source mutations on both widths. Keep map iteration, writable borrows across helper calls, fallible helpers after writes and calls into other loops outside this increment. Future extensions need an explicit account of which memory and fuel cross a call.

<a id="m25-44"></a>

## 25–44. Compose sequential Go programs

A caller should retain its proof when an operation moves into a helper, when two names refer to the same memory or when a loop replaces repeated statements. The examples below specify proposed acceptance targets. An entry here does not claim that a feature is supported.

**First wave.** [Function effects](milestones/milestone-25.md) now support [read-only helper arguments](milestones/milestone-27.md), [loop calls](milestones/milestone-29.md) and [string operations](milestones/milestone-33.md). [Nested records](milestones/milestone-31.md) and [composite specialization](milestones/milestone-37.md) extend the supported value types. Each report documents the restrictions that remain.

**Second wave.** [Memory on failure](milestones/milestone-26.md) makes writes observable through [helper calls](milestones/milestone-28.md) and [mutable loops](milestones/milestone-30.md). The other three reports cover [typed collections](milestones/milestone-32.md), [local maps](milestones/milestone-34.md) and [callbacks](milestones/milestone-38.md).

**Third wave.** The [slice](milestones/milestone-35.md), [pointer](milestones/milestone-36.md) and [closure](milestones/milestone-39.md) reports describe which writes an observer can see. The other reports cover [interface values and typed nils](milestones/milestone-40.md), [recovery across calls](milestones/milestone-41.md) and [tail recursion with explicit fuel](milestones/milestone-42.md). Each documents the supported subset, native Go comparisons and negative tests.

**Fourth wave.** [Stable map iteration](milestones/milestone-43.md) covers both orders of a local Boolean-keyed map. The sum proof quantifies over the order argument. The first-key proof refutes a fixed answer. For the four library targets, replay used Go 1.26.12 and 1.27.5 on linux/386 and linux/amd64.

| Installed target | Result and boundary |
|---|---|
| [slices.IndexFunc](milestones/milestone-44-indexfunc.md) | Replayed the first-match proofs for three predicates on byte slices. |
| [slices.Delete](milestones/milestone-44-delete.md) | Proved the retained prefix and suffix, cleared spare cells and invalid-interval behavior on a private uint64 copy with nonnegative bounds. |
| [strings.Compare](milestones/milestone-44-compare.md) | Blocked at an assembly call. Native comparisons against a separate Go implementation cover examples only. |
| [maps.Clone](milestones/milestone-44-clone.md) | Blocked at the map result. The implementation delegates to a runtime helper without an SSA body, independently of map iteration. |

### A. Effects, memory and control flow

| Milestone | Acceptance target | Needs |
|---|---|---|
| 25. Function effects | Derive transitive memory reads and writes, panic potential and fuel requirements from validated IR. Preserve ownership and alias assumptions. Reject forged or stale evidence and keep existing proofs replayable. | 24 |
| 26. Memory on failure | In [Risky and LateWrite](../../testdata/conformance/m24_composition/rejected.go), preserve an earlier map write after division by zero or a later nil write. Reversing the writes must change the observation. | 25 |
| 27. Read-only memory arguments | Extract a read into a pointer, slice or map helper. After a caller write, a shared observer sees the change and an independent observer keeps its old value. Reject hidden writes and escapes. | 25 |
| 28. Writable memory arguments | Verify a helper updating two caller-owned accounts, including self-transfer and failure after the first write. Return the resulting memory to the caller. | 26, 27 |
| 29. Loops across calls | Invoke a looping helper from an outer loop. Count visits to both headers, including their final tests. Prove the exact budget boundary and stability with extra fuel. | 25 |
| 30. Mutable loop state | Verify [Cycle](../../testdata/conformance/m24_composition/rejected.go) and equivalent record and slice updates. Cover zero trips, early exits, wraparound and panic after completed iterations. | 26, 29 |

Keep one account of effects across call admission, evaluation, Lean planning and evidence replay. Separate a successful return, a panic with observable state and fuel exhaustion. Reject malformed IR before execution. A call that the current representation cannot express stays unsupported.

### B. Values and storage

| Milestone | Acceptance target | Needs |
|---|---|---|
| 31. Composite records | Copy a nested value struct, update a promoted field in the copy and prove that the original is unchanged. Resolve field paths even when leaf names repeat. | 24 |
| 32. Typed arrays and slices | Read and update named collections at each supported integer width. Distinguish array value copies from shared slice contents and check bounds. | 31 |
| 33. Strings | Compare concatenated strings in byte order, copy between strings and byte slices, and range over malformed UTF-8 with the correct byte offsets and replacement runes. | 24 |
| 34. Maps | Count integer and string keys with typed values. Exercise make, lookup, delete and clear. Distinguish absent entries, stored zeroes and nil maps. | 33, 30 for counting loops |
| 35. Slice ownership and aliasing | Verify an overlapping copy and its count. Prove when append reuses capacity, which windows see writes and when allocation isolates an earlier observer. | 32 |
| 36. Pointer identity | Select among three objects at a branch, follow a reference field and update the selected object. Check local allocation, nilness and every supported alias partition. | 28, 31 |

### C. Generic and dynamic calls

| Milestone | Acceptance target | Needs |
|---|---|---|
| 37. Generic composition | Instantiate one algorithm at several composite types in a single call graph. Bind each proof to its concrete types and reject a substituted specialization. | 24 |
| 38. Function values | Verify a search such as slices.IndexFunc with a supplied predicate, a method value and an immutable capture. | 37, 29 for looping helpers |
| 39. Mutable closures | Call two closures sharing a captured counter. Distinguish the shared cell from a second factory invocation and preserve updates across calls. | 38, 28 |
| 40. Interface values | Dispatch on record and pointer implementations. Verify type assertions, type switches, equality, a nil interface and an interface containing a typed nil. | 38, 31 |
| 41. Cross-frame unwinding | Trigger an implicit fault in a callee and prove that deferred cleanup, direct recovery and named results expose the right state in the caller. | 28 |
| 42. Recursion | Verify recursive binary search and a mutually recursive predicate with explicit termination or fuel obligations. Exercise a budget one step too small. | 29 |

### D. Unspecified order and integration

| Milestone | Acceptance target | Needs |
|---|---|---|
| 43. Map iteration | Prove an order-independent reduction for every permitted order. An order-sensitive first-key claim must fail. Begin with stable maps and state the restrictions on mutation. | 30, 34 |
| 44. Standard-library integration | Verify real implementations across multiple features, targeting strings.Compare, slices.Delete, slices.IndexFunc and maps.Clone. Record the exact Go revision and any remaining blockers per target. | 33, 35, 38, 43 |

### Review and delivery

Give each independent change its own PR. Stack dependent changes on the branch that supplies their prerequisite. Before opening a PR, review the diff against its parent, run targeted checks and document the supported subset, remaining rejections and any trusted lowering steps. Recheck the combined tree before merging sibling changes.

Use the [shared replay helpers](../../internal/core/oracle_replay_test.go) and the [M24 differential test](../../internal/core/composition_oracle_test.go) as a reference. Compare native Go, fresh and JSON-restored IR, executable Lean and quoted Lean on linux/386 and linux/amd64 when applicable. For infrastructure changes, exercise existing call sites and corrupt the derived evidence or serialized IR. Follow the [CI tiers](../testing-and-ci.md) for full regression runs.

**Longer-term work.** Plan concurrency and the Go memory model, floating-point and complex arithmetic, unsafe memory and layout, reflection, package initialization and external effects separately. The sequence above covers a growing sequential subset.

## Evidence required for every target

1. **Identify the program.** Load the actual package and record source, dependency, build, toolchain, specialization, IR, contract and proof identities. Keep adapted examples labeled separately.
2. **Check both claims.** Report translation agreement and algorithm correctness independently. List trusted steps and unsupported operations. Never count an exhausted budget or failed proof as a counterexample.
3. **Try to break it.** Compare native Go, IR evaluation and generated Lean on boundary inputs. Hold the IR fixed and corrupt the renderer. Separately mutate Go behavior under the original contract and record a distinguishing input where safe.
4. **Replay from scratch.** Run the [verification suite](../../scripts/verify.sh) and check target-specific proofs. Report any new frontend rules required per target. A toolchain upgrade triggers fresh extraction and replay.

## Source map

The target list follows the Go 1.26.12 sources in [slices.go](https://github.com/golang/go/blob/go1.26.12/src/slices/slices.go), [sort.go](https://github.com/golang/go/blob/go1.26.12/src/slices/sort.go), [zsortordered.go](https://github.com/golang/go/blob/go1.26.12/src/slices/zsortordered.go), [cmp.go](https://github.com/golang/go/blob/go1.26.12/src/cmp/cmp.go) and [bits.go](https://github.com/golang/go/blob/go1.26.12/src/math/bits/bits.go). The installed source selected by the build manifest is authoritative for replay.
