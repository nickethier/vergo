# Phase 2 · Loop verification

The first milestone is an end-to-end proof of [LowerBound](../examples/search/search.go) extracted from Go. The working profile deliberately limits the shape of the loop. General loop verification, verified call composition and formal translation validation remain open.

## How the proof reaches the implementation

1. [Extraction](../internal/loop/load.go) constructs public SSA for a package-level function. It identifies loop state by the incoming values zero and slice length, so variable names and declaration order can change. It follows actual comparisons, reads, arithmetic and back edges. It rejects instructions whose partial effects cannot be preserved in the expression tree.
2. [Validation](../internal/loop/validate.go) checks the normalized initial pair, typed operations, constant ranges, positive constant divisors and tree limits. The [reference evaluator](../internal/loop/eval.go) evaluates both back-edge values before assigning either one.
3. [Lean generation](../internal/loop/render.go) emits a step function with three outcomes. A transition updates both indices. A return supplies an index. Invalid arithmetic or an invalid read prevents a successful return. Nonnegative natural arithmetic is guarded against negative subtraction and overflow at the target's signed index width.
4. [Contract binding](../cmd/vergo/loop.go) fixes the proposition before inserting a reviewed tactic fragment. The model must return `some i`. The runner yields `none` if its step budget runs out or a guard fails. Consequently a successful theorem rules out both outcomes on the specified domain. A particular run returning `none` alone cannot establish nontermination.
5. [Verification](../internal/check/check.go) runs Lean in a fresh directory and audits the declaration's transitive axioms. The scalar and search profiles share the evidence and replay checks. No success is cached.

## The invariant

Let the undecided interval be [lo, hi). Its endpoints satisfy 0 ≤ lo ≤ hi ≤ len(xs). Every item before lo is less than the key. Every item at or beyond hi is at least the key. The remaining step budget exceeds hi − lo.

When lo < hi, the midpoint is in the interval. Sortedness lets the proof extend either the prefix or the suffix while strictly shrinking the interval. At equality the two facts give the exact partition, including the leftmost occurrence of a duplicate. The [proof](../examples/search/LowerBound.proof) uses induction on the step budget and discharges the arithmetic guards at each transition. The bound is sufficient to establish termination. It is not a logarithmic complexity proof.

## Supported domain

- One read-only, stable slice, one key, two loop-carried int variables initialized to zero and length, and an acyclic decision tree inside the loop. Numeric comparisons, index addition and subtraction, division by a positive constant and selected indexed reads are supported.
- The target Go type sizes determine the index limit. The theorem assumes a length below 2^(int width − 1). It quantifies over natural values for elements and keys, which includes every uint64 value because the profile only compares them.
- Nil and empty slices share the same content model. No concurrent writes, mutation, additional loops, arbitrary helper calls, pointer effects or general signed wraparound. The extractor may conservatively reject equivalent code with extra joins or reordered operations.
- The IR validator limits expression depth to 128 and expanded nodes to 4,096. The Go evaluator distinguishes invalid operations from exhausted steps. On a 32-bit host the evaluator also requires its returned index to fit a host int.
- The Go-to-model connection is tested, not formally proved. A passing theorem is conditional on faithful extraction and the sortedness and stability assumptions. The profile supplies its own contract. It does not accept scalar JSON contracts or the witness command.

## Replay and negative controls

Run the [repository quickstart](../README.md#verify-binary-search) and `sh scripts/verify.sh`. The [CLI tests](../cmd/vergo/loop_test.go) apply the same proof to linux/amd64 and linux/386 models. Cross-target checks use Go type sizes, without requiring a second native machine.

| Change | Expected evidence |
|---|---|
| Use ≤ instead of < for the item comparison | The proof fails. The first position for 3 in [1, 3, 3, 9] changes from 1 to 3. |
| Assign lo = mid instead of mid + 1 | The proof fails. The bounded evaluator exhausts its budget on [1] with key 2. The test never runs that mutant natively. |
| Access mid + 1 or mid − 1 | Small inputs expose invalid reads. The model cannot report a successful index on those paths. |
| Write into the slice or introduce an extra loop | Extraction rejects the function. |

The [differential suite](../internal/loop/differential_test.go) compares 3,075 native observations with the evaluator across five variants. Lean checks 50 examples derived from those observations and two additional cases for the stalled loop. The suite includes unsorted inputs to exercise execution fidelity beyond the theorem's domain. The counts describe tests, separate from the universal proof.

## Next experiments

| Track | Prototype | Acceptance criterion |
|---|---|---|
| General loops | Generalize the index pair to typed header parameters. Use modular Sum8 as the second algorithm. | Preserve the lower-bound proof, prove the sum for all byte inputs and reject a dropped addition. |
| Composition | Extract a pure midpoint helper and consume a checked summary at the call site. | A change in the helper invalidates caller evidence. A missing proof leaves the caller unresolved. |
| Translation validation | Implement an independent Lean execution relation over the extracted IR and generate step-equivalence obligations. | Validate each supported transition and catch a reversed comparison or swapped back-edge argument while holding the IR fixed. |

Keep the profiles separate until a shared representation can meet both suites without weakening the contracts.
