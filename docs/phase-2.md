# Phase 2 · Loop verification

The loop profiles share typed validation. Byte loops and inline slice searches have independently interpreted transition models with checked agreement theorems. The helper-based search checks a separate midpoint lemma and still trusts call lowering. All profiles trust Go extraction.

## Byte loops and translation validation

[Sum8](../examples/sum/sum.go) is the acceptance case. The [frontend](../internal/transition/load.go) identifies a loop header from public SSA and assigns a typed slot to each loop-carried phi. All right-hand sides for a back edge read the old slots. This matters for simultaneous updates such as the Fibonacci recurrence. Internal joins are specialized to each incoming path.

The current byte profile accepts a single natural loop entered directly after the preheader, one or more byte slots, byte parameters, addition, subtraction, comparisons, branches, early returns and a single byte result. It rejects extra cycles, effects, calls and unsupported arithmetic. All loop profiles validate tree size and depth. Slot count is independent of the algorithm, but mixed-width state is outside the current subset.

The [renderer](../internal/transition/render.go) generates a Lean step function with positional parameters. The [certificate generator](../internal/transition/certificate.go) independently encodes the program as constructors and gives them a list-based interpreter. Lean checks the following claims for each accepted byte-loop translation.

1. For all arguments and header values, the two step functions agree on the returned value or the entire vector of successor slots.
2. By induction on the remaining step count, the two runners agree. The final equality includes initialization and the 256-visit budget.

The CLI command `validate` checks this agreement alone. The command `check` requires both agreement and a separate algorithm proof. The generated contract quantifies over every input below 256 and requires an actual result satisfying the JSON postcondition. Even a trivial postcondition cannot make `none` a success. A 256-visit limit can exclude a terminating loop. The last exit test consumes one visit. The [Sum8 proof](../examples/sum/Sum8.proof) establishes that n+1 visits suffice using the invariant that the accumulator equals the mathematical prefix sum modulo 256. The JSON variable `out` denotes the returned natural number.

The boundary starts at the quoted IR. The Go extractor, the code that constructs the Lean data, the interpreter definitions and agreement observations are trusted. There is no checked equivalence to compiled Go. The [search adapter](../internal/loop/typed.go) also validates the two-index program under the shared typed representation, expanding a validated helper for that view. The search prover still uses its own guarded model. No byte-loop certificate is claimed for search.

### Reproduction and controls

Use the [README commands](../README.md#verify-a-loop). To inspect all declarations, substitute `emit` for `check` and redirect to a Lean source file. On success, JSON evidence includes the IR, model, certificate, proof and contract digests for byte checks. A standalone translation check does not require a proof file or algorithm contract.

- [Differential checks](../internal/transition/differential_test.go) enumerate all 256 inputs of Sum8, Countdown, Fibonacci, Branch and DropLast. The IR evaluator and Lean execution each compare against 1,280 native observations. Stalled is exercised only with bounded evaluators. These are executable comparisons, separate from the kernel proof.
- [Translation controls](../internal/transition/certificate_test.go) hold the quoted IR fixed while reversing a comparison, swapping successor values or modifying initialization. Each changed model must compile and then fail agreement.
- [CLI controls](../cmd/vergo/phase2_test.go) demonstrate that DropLast passes translation validation and fails the original algorithm proof. Input 2 independently shows the defect.

## Standard library slice search

Run the [standard library example](../README.md#verify-gos-slicesindex) with Go 1.26.12. The [extractor](../internal/loop/index.go) loads the installed `slices` package and checks that its generic signature admits `Index[[]uint64, uint64]`. It matches the actual SSA instructions, operands, phi edges and branch destinations. A changed loop shape can require a frontend update. This is a narrow specialization, with no claim for arbitrary comparable types or generic functions.

The range phi starts at −1 and increments before the bounds test. Vergo carries the incremented index as the first slot and the fixed slice length as the second. It uses length as the internal miss sentinel. The extracted IR records `MissMinusOne` and the signed Lean wrapper decodes the sentinel to −1. A failed guard or exhausted budget remains `none`. Nil and empty slices are indistinguishable for these reads.

The [Index proof](../examples/slices/Index.proof) maintains that every position before the current index differs from the key. A match is therefore the first. Reaching the end establishes absence. The proof also shows that each read is in bounds, increment fits a Go int and length plus one header visits suffice. The length bound uses the target architecture. The proof works on unsorted data and duplicates. As with binary search, the slice must remain stable throughout execution.

### Slice translation checks

The [certificate generator](../internal/transition/slice.go) quotes the shared two-slot IR into a [Lean interpreter](../internal/transition/slice.lean). It checks step equality for every slice, key and pair of indices, including invalid operations. Induction on fuel gives runner equality. The final theorem includes initialization, the step budget and, for Index, signed decoding. Agreement applies to the normalized loop. The SSA match, normalization, specialization, quotation and semantics of the interpreter are trusted. The inline lower-bound proof uses the same certificate. The helper path rejects standalone validation because its explicit call is absent from the normalized IR.

[Tests](../internal/loop/differential_test.go) compare the evaluator to native `slices.Index` on 615 inputs and reject five source mutations. [CLI tests](../cmd/vergo/slice_test.go) replay the contract for linux/386 and linux/amd64, then hold the quoted IR fixed while weakening the bounds check, weakening the increment guard or changing the miss value. Each altered model fails its certificate.

## Binary search and checked calls

The [inline algorithm](../examples/search/search.go) and [version with a midpoint helper](../examples/search/helper.go) share the lower-bound contract. The second path supports one direct same-package leaf called with the current indices in the true branch of lo < hi. The helper must be a single block with pure, supported index arithmetic. Its body is extracted independently. Vergo requires a supplied [helper proof](../examples/search/Midpoint.proof) and checks the exact midpoint result for ordered, representable indices. The [caller proof](../examples/search/LowerBoundHelper.proof) establishes those preconditions before rewriting the call with the lemma.

Missing proof input leaves the check unresolved. Replacing division by two with division by three changes the extracted body and breaks the helper contract, even if the alternative pivot might still support a correct search. The CLI includes the helper proof digest and rechecks it before reporting success. The profile does not support arbitrary call graphs or recursive calls.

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
- Nil and empty slices share the same content model. No concurrent writes, mutation, additional loops, calls outside the midpoint subset, pointer effects or general signed wraparound. The extractor may conservatively reject equivalent code with extra joins or reordered operations.
- The IR validator limits expression depth to 128 and expanded nodes to 4,096. The Go evaluator distinguishes invalid operations from exhausted steps. On a 32-bit host the evaluator also requires its returned index to fit a host int.
- The Go-to-model connection is tested, not formally proved. A passing theorem is conditional on faithful extraction and the sortedness and stability assumptions. The profile supplies its own contract. It does not accept scalar JSON contracts or the witness command.

## Replay and negative controls

Run the [repository quickstart](../README.md#verify-binary-search-and-its-helper) and `sh scripts/verify.sh`. The [CLI tests](../cmd/vergo/loop_test.go) apply the same proof to linux/amd64 and linux/386 models. Cross-target checks use Go type sizes, without requiring a second native machine.

| Change | Expected evidence |
|---|---|
| Use ≤ instead of < for the item comparison | The proof fails. The first position for 3 in [1, 3, 3, 9] changes from 1 to 3. |
| Assign lo = mid instead of mid + 1 | The proof fails. The bounded evaluator exhausts its budget on [1] with key 2. The test never runs that mutant natively. |
| Access mid + 1 or mid − 1 | Small inputs expose invalid reads. The model cannot report a successful index on those paths. |
| Write into the slice or introduce an extra loop | Extraction rejects the function. |

The [differential suite](../internal/loop/differential_test.go) compares 3,075 native observations with the evaluator across five variants. Lean checks 50 examples derived from those observations and two additional cases for the stalled loop. The suite includes unsorted inputs to exercise execution fidelity beyond the theorem's domain. The counts describe tests, separate from the universal proof.

## Remaining work

- Generalize range extraction beyond the Index shape. A candidate is `slices.Equal`, which needs two stable slices, a length precheck and a Boolean result.
- Replace the single midpoint contract with typed function contracts and explicit caller obligations.
- Investigate mixed-width state and user-defined termination measures for loops that need more than 256 visits.
