# Logical verification design

This page is the proposed L0–L8 design. It is not the production path. Production Lean verification remains authoritative. See [architecture](../architecture.md) for the current path.

## Shared contracts

Design v1 governs the logical IR track. These are internal responsibilities and invariants. The [production trust boundary](../contributor/obligations.md) remains in force. L0 adds no runtime API, receipt format, command or trusted inference rule.

## Values shared across stages

| Value | Owner | Required contents and invariant |
|---|---|---|
| Obligation | Condition generator | Logic version, semantics version, target word width, ordered typed inputs, typed expression DAG, ordered Boolean assumptions, one Boolean conclusion, dependency IDs. Denotes universal closure of the implication from all assumptions to the conclusion. |
| ObligationID | Logic validator | Digest of the canonical, validated fields above. Names and source spans live in a separate provenance map. Equal IDs require a canonical content check at reuse. |
| Plan | Condition generator | Nonempty required roots, complete dependency graph, provenance and the current source manifest. Reject cycles, missing nodes and incomplete lowering. A dependency records a required check. It grants no implicit premise. |
| Request | Planner | Validated obligation, request ID, budget, allowed engines and required evidence policy. Execution choices never change the proposition. |
| Attempt | Engine | Echo request and obligation IDs. Return exactly one of candidate, witness, unknown, unsupported, timeout, cancelled or error. Include typed payload for candidate or witness and a reason for all other outcomes. |
| Certificate | Native producer | Versioned derivation bound to an ObligationID. The checker reconstructs every step against the expected obligation. |
| Check | Trusted adapter | For an accepted artifact bind obligation, artifact digest, check kind, checker build, environment and policy including axiom audit where applicable. Kinds are native, lean and lean-replay. Replay also binds the native certificate digest. |
| Decision | Policy evaluator | checked, refuted, unresolved or invalid. Record required checks, actual checks, diagnostics and source binding. Only checked satisfies a proof request. |

## Composition

The initial fragment uses total Bool, BV8 and BV64 expressions with arg, const, add, sub, lt, le, eq, not and ite. Arithmetic wraps and comparisons on words are unsigned. Keep the target word width separate from expression width. Reject unsupported effects and partial operations. Never drop a path or replace it with an unconstrained assumption.

Native and Lean checkers receive the expected obligation independently of the producer. Policy native requires a native check. Policy lean requires an audited Lean check of the goal. Policy both requires native and audited Lean checks of the same obligation. Policy replay requires a native check and audited Lean reconstruction of that exact certificate. A lean-replay check also establishes the goal. Fresh and persistent are Lean process choices. An automatic planner may try permitted engines without relaxing the required policy.

Only the policy evaluator can accept a complete plan. Require every root and transitive dependency to pass. Replay witnesses against the original Go rule and its preconditions before reporting a source refutation. An unconfirmed witness leaves the source unresolved. Malformed inputs, invalid certificates and conflicting evidence fail closed as invalid. A resource limit or unsupported fragment cannot prove or refute a claim. Keep experiment results outside production receipts.

## Single-obligation dispatch

The [internal engine package](../../internal/engine) implements the request and attempt boundary. A planner validates the source plan, supplies an independent goal and allocates a unique ID per attempt. Call engine.Execute with a live context, remaining time and one permitted engine. Implementations must observe the derived deadline and finish cleanup before returning. The dispatcher rejects malformed replies separately from operational failures and discards late results. It checks a witness against the implication on that assignment. Source replay remains mandatory.

Allowed engines constrain dispatch. Required evidence constrains later acceptance. A candidate alone satisfies no policy, even when the producing engine also ran a checker. Keep any audited result separately bound to that exact artifact, goal and environment. Neither engine may report plan success.

## Logical IR

This design specifies L1 and L2 under the [L0 contracts](#shared-contracts). The [pilot translation](../../internal/proofbench/logic/lower.go) supplies examples. Its JSON messages and benchmark digests stay private to the experiment.

## L1 expression validation

An obligation means that for every assignment to the ordered inputs, if all assumptions hold then the conclusion holds. An empty assumption list means true. Both assumptions and conclusion reference Boolean nodes. Every input is universally quantified, including unused inputs.

Validate every node before exposing an immutable graph. Number nodes and inputs from zero. Require exact arity, earlier child indices, in-range input indices, valid literals and an exact match between declared and inferred result sorts. In this table T is any one sort and W is either BV8 or BV64. Repeated letters require equal sorts.

| Opcode | Operands | Result | Meaning |
|---|---|---|---|
| 1 arg | input index | declared input sort | Positional binding |
| 2 const | literal | literal sort | Exact value |
| 3 add, 4 sub | W, W | W | Arithmetic modulo two raised to the word's bit width |
| 5 lt, 6 le | W, W | Bool | Unsigned comparison |
| 7 eq | T, T | Bool | Value equality |
| 8 not | Bool | Bool | Negation |
| 9 ite | Bool, T, T | T | Choose second operand when true, third otherwise |

Reject unknown versions, tags, unbound roots, malformed lengths and trailing bytes. Bound allocation, traversal and inlining before expansion. Budget exhaustion leaves verification unresolved.

## Canonical bytes

Traverse assumptions in order followed by the conclusion. Visit operands left to right, emitting each structurally distinct node once in postorder. Intern by opcode, sort and exact payload including canonical child indices. Memoize visited nodes to preserve sharing. Exclude unreachable nodes after validation. Reject noncanonical serialized input by comparing with re-encoded bytes. Preserve operand and assumption order. Logical simplification requires separate justification.

Use unsigned big-endian integers. Counts, indices and versions are four bytes. Each list starts with its count. Concatenate these fields without padding.

1. ASCII `vergo.obligation` and one zero byte.
2. Logic version 1, semantics version 1 and one byte for target width (32 or 64).
3. Input sort list. Sort codes are one byte each, Bool = 1, BV8 = 2, BV64 = 3.
4. Node list. Each node has a one-byte opcode, one-byte result sort and payload. Encode arg as an input index, const as one byte for Bool (0 or 1) or BV8 and eight bytes for BV64. Other payloads contain exactly the child indices specified above.
5. Assumption index list, conclusion index and list of distinct dependency IDs sorted by raw bytes.

ObligationID is SHA-256 of these bytes. Encode each dependency as 32 raw bytes. Compute dependencies first. Reject mismatched IDs, cycles, missing checks and conflicting contents under one ID. Bind provenance to the current plan separately. Change the logic version for encoding or logical meaning changes and the semantics version for changes to Go interpretation.

## L2 generation

Rebuild and validate the selected [semantic program](../../internal/core) from current sources. Admit only total, pure, acyclic, single-result scalar functions and Boolean rules in this fragment. Check discarded computations too. Reject unknowns, erased behavior, unsupported effects, possible panics and incomplete paths. Inline calls by substituting typed arguments. Translate greater comparisons by reversing operands. Lower both sides of every branch into ite. Carry reviewed explicit preconditions as ordered assumptions and record their origin. Without an explicit contract start with no assumptions.

A dependency edge requires independent discharge. Inlining grants no callee assumptions. For a reviewed callee precondition P and argument expression a, generate a separate Boolean conclusion P(a) under the caller assumptions and the path condition at each call site. For example, two calls on opposite sides of a branch require two checks, one assuming the test and the other its negation. Never assume P(a) in its own proof. Record the call site and path in provenance even when identical obligations share an ID. Require the callee contract proof as a dependency before using any modular summary. Until that composition is justified, inline or report unsupported. Regenerate all required roots from the selected rules before checking plan completeness.

### Using a scalar plan

[condition.Generate](../../internal/condition/plan.go) takes the directory, rule filter, reviewed clauses and package patterns. It uses the current Go build context and rejects the entire selection on discovery errors, unsupported rules or an empty result. Keep the selection and contracts under reviewer control. Pass them independently to `Plan.Validate` to regenerate the plan. Supplying a smaller selection changes the question.

- Each `Requires` names a package-qualified function, a unique clause label for that function and an unconditional, dependency-free [logic obligation](../../internal/logic/README.md) whose conclusion is the predicate. The width and all input sorts must match. Unused clauses fail generation. This interface takes already reviewed predicates. It does not parse Lean contracts.
- `Manifest` records each declaration, signature, digest of the validated semantic program including its callees and ordered premise labels. The plan retains the exact clauses. Validation compares the regenerated content and provenance, including locations. A source edit that preserves the semantic program and recorded metadata can preserve the plan. This binding does not replace production build evidence.
- `Roots` lists every selected rule occurrence. Follow each claim’s dependency IDs with `Lookup` to obtain the claims and all their origins. The [lowerer](../../internal/condition/lower.go) inlines each call at its dominating check, even when the result is discarded. Uses of the result share the same expression. Nested callees inherit root assumptions and branch conditions. Each call clause becomes an independent dependency of the root. The implementation never consumes a callee summary.
- The plan uses L1 list limits, a shared 4 MiB budget for canonical claims, origins and reviewed clauses, and a separate 1,048,576-unit work budget for traversal, path bytes, predicate substitution and repeated canonicalization. Exhaustion returns `logic.ErrLimit` without a partial plan. These limits apply after Go extraction and core validation.

Run `go test ./internal/condition` for the [differential and rejection tests](../../internal/condition/plan_test.go). The scalar suite compares against the existing core evaluator over every byte pair, both Boolean inputs and 121 pairs at 64-bit boundaries. Neither successful generation nor one checked root establishes the plan.

### N1 word semantics

The [extended codec](../../internal/logic/README.md) preserves all original IDs and selects [version 2](#native-extension-contracts) for extended canonical content. The condition generator resolves int, uint and uintptr using the program target. It handles signed and unsigned 8, 16, 32 and 64 bit arithmetic, multiplication, conversions, bitwise operations and shifts with unsigned counts. It retains both paths of short-circuit Boolean branches, substitutes incoming values together at acyclic joins and charges expansion to the existing work limit. Signed shift counts, partial operations and effects without modeled checks remain unsupported.

[Lean rendering](../../internal/leanengine/render.go) uses bit patterns for words. Comparisons, widening and right shifts consult source signedness. A shift by at least the word width gives zero or sign fill, so rendering caps the count at that width before reduction. The [word comparisons](../../internal/leanengine/words_test.go) check concrete compiled Go results against both evaluation and an audited Lean conjunction. The [lowering tests](../../internal/condition/words_test.go) exercise linux/386 and linux/amd64 semantics.

On the N0 snapshot, ten shop rules reached search after N1. Eight were unsupported by the original prover and two returned unknown. The remaining first blockers were totality or implicit assumptions (638), operations (5), inputs (4), checks (3) and signature matching (1). The scalar controls retained their original outcomes. Lowering alone earns no proof credit.

## Conformance examples

For [RuleOverflow](../../internal/proofbench/testdata/scalar/scalar_test.go), use two BV8 inputs, empty assumptions and no dependencies. The nodes in order are `arg(0)`, `arg(1)`, `add(0,1)`, `le(0,2)`. The conclusion index is 3. On a 64-bit target the expected ID in hexadecimal is `8b77a30d70e0364f306fdfc521ed51b38938247fe6fae85b3abefa51adb9f913`. Inputs 1 and 255 produce zero after addition and falsify the rule.

RuleGuarded instead concludes `ite(lt(sub(255,x),y),true,le(x,add(x,y)))`. The guard remains in the expression. The pair (1, 255) takes the true branch. At the boundary (1, 254) satisfies the comparison. Test all byte pairs against compiled Go. Require stable IDs under source renaming and alternative graph construction orders, and different IDs when the guard, assumptions, target width or dependencies change.

## Native certificates

This L0 design specifies the L4–L6 handoff under the [shared contracts](#shared-contracts). The first target is a small, auditable Go checker for equalities. A valid obligation can fall outside this calculus.

## L4 · Check a derivation

The checker receives an independently validated obligation and untrusted bytes. A v1 certificate contains the format version, expected ObligationID and a nonempty ordered list of steps. Each step contains a rule tag and exactly its listed operands. Expression references index the expected canonical DAG. Premise references index strictly earlier steps, starting at zero. No certificate can supply expressions, hypotheses, dependencies or executable code.

Every step derives a fact under the same ordered assumptions. For every input satisfying those assumptions, `Equal(a,b)` says that the two same-sort expressions have equal values and `Holds(p)` says the Boolean expression evaluates to true. The kernel reconstructs the facts and checks all sorts, indices and side conditions. Matching expressions requires identical canonical nodes.

| Rule and operands | Required match | Derived fact |
|---|---|---|
| `assume(i)` | Assumption at index i is p | Holds(p) |
| `refl(a)` | a is any node | Equal(a,a) |
| `symm(i)` | Step i derives Equal(a,b) | Equal(b,a) |
| `trans(i,j)` | Steps derive Equal(a,b) and Equal(b,c) in order | Equal(a,c) |
| `doubleNot(a)` | a is not(not(x)) | Equal(a,x) |
| `cancel(a)` | a is sub(add(x,y),y) at one BV width | Equal(a,x) |
| `eqTrue(p,i)` | p is eq(a,b) and i derives Equal(a,b) | Holds(p) |

Double negation follows by the two Boolean cases. Cancellation follows from addition and subtraction modulo the same power of two, including overflow. Neither rule permits erasing a guard or changing a comparison.

Require the last fact to be Holds of the exact expected conclusion. Reject unused steps, unknown fields or tags, duplicate fields, trailing bytes and malformed references. Bound bytes, allocations and step count before allocation. Traverse iteratively, polling cancellation. Budget exhaustion leaves the attempt unresolved. An invalid derivation is invalid evidence. Only a successful check yields a native Check for the exact artifact bytes and expected obligation.

### Internal v1 encoding

The [format package](../../internal/certificate/format) defines constants for the checker and future producers. All integers except tags are unsigned four-byte big-endian values. Concatenate the following without padding.

1. ASCII `vergo.certificate` and one zero byte.
2. Version 1, 32 raw bytes of the expected [obligation ID](#canonical-bytes), then the step count.
3. For each step, a one-byte tag from 1 through 7 in the table order above and the operands in the order shown. Only `trans` and `eqTrue` take two operands. Every other step has one.

The [checker](../../internal/certificate) trusts L1 validation for node arities, types, widths and operand bounds. Its remaining trusted dependencies are the v1 constants, decoder, rule kernel, Go implementation and standard library, including SHA-256. A certificate cannot declare a width or substitute its own context. The checker matches references against canonical nodes and their exact operands. A nonfinal step must be used by at least one later step. Since each premise precedes its user, every such chain ends at the final step.

`Check(ctx, expected, wire)` returns the obligation ID and SHA-256 digest of the exact certificate bytes on success. A failure returns a zero result. Invalid evidence matches `certificate.ErrInvalid`. Budget exhaustion matches `logic.ErrLimit`, and cancellation or timeout returns the context error. The checker polls before work, at each step, during the use scan and after hashing. The caller supplies a stable obligation and byte slice for the duration of the call.

The result covers one derivation. A future trusted adapter must additionally bind checker build, environment and policy. The plan evaluator still needs to require each dependency and root. Experimental results stay outside production receipts.

### Worked example

For [RuleInverse](../../internal/proofbench/testdata/scalar/scalar_test.go), let x and y be BV8 inputs, a be sub(add(x,y),y) and p be eq(a,x). There are no assumptions. Symbols below stand for canonical node indices.

| Step | Instruction | Reconstructed fact |
|---|---|---|
| 0 | `cancel(a)` | Equal(a,x) |
| 1 | `eqTrue(p,0)` | Holds(p) |

The same two steps work at BV64 with that obligation's own ID and node references. Replacing the second y with x invalidates step 0 even when the producer recomputes the ID.

For the 64-bit target with BV8 inputs, the canonical nodes are x, y, add(0,1), sub(2,1), eq(3,0). The obligation ID is `0a6462fdad838986deb17bb32cbca4573f61d2f298342ea2d1b4783e3faf0447`. Step bytes `0600000003070000000400000000` yield a 72-byte certificate with digest `61635ae0c8fe7f09a2cde4526750b90c5366650ced92c8fd104758f82c8ff696`.

### Checking cost

The checker limits certificates to 65,536 steps and 589,882 bytes. It verifies byte and count bounds and checks that the body can fit the declared steps before allocating the fact table. It reads the wire once for reconstruction and once for hashing. It copies the bounded expected spec once and stores one fixed-size fact per step. Runtime and space are linear in the size of the obligation and the number of steps, including when many steps share premises.

The following medians use three runs on a shared AMD EPYC 9V74 Linux amd64 host with Go 1.26.12. Both benchmarks check the same small obligation, including digest computation. The longer derivation reuses one equality twice at each transitivity step.

| Derivation | Steps | Time per check | Allocated bytes per check |
|---|---:|---:|---:|
| RuleInverse | 2 | 662 ns | 240 |
| Shared premises | 65,536 | 2.00 ms | 786,680 |

```sh
go test -race ./internal/certificate/...
go test ./internal/certificate -run '^$' -fuzz '^FuzzCheck$' -fuzztime 10s -parallel 3
go test ./internal/certificate -run '^$' -bench BenchmarkCheck -benchmem -benchtime=300ms -count=3
```

## L5 · Produce candidates

The [native runner](../../internal/native/native.go) handles one L1 obligation at a time through [engine.Execute](../../internal/engine). It uses only Go and returns an untrusted `vergo.certificate/v1` candidate after a separate [L4 check](../../internal/certificate/check.go) against the request's expected obligation. Callers must check the exact artifact independently before using it as evidence. A candidate cannot discharge dependencies, change a Lean requirement or establish a source verdict.

Search takes the first exact matching hypothesis. Otherwise an equality starts two paths at its operands. At each step reduce the larger canonical node index by double negation or cancellation. There is at most one applicable reduction at a node, and the target always has a smaller index. Thus the larger index strictly decreases, no pair can repeat and no table of visited pairs is needed. Stop at the first common node. Use transitivity along each path, reverse the right path by symmetry and join them. Identical operands use reflexivity. Only reachable proof steps are emitted. The step budget is checked before expansion. Search is iterative and linear in the size of the validated obligation.

If reduction fails, probe four model assignments in order. Use all zeros, all ones, then alternate maximum values and ones with each parity first. A witness must satisfy every premise and falsify the conclusion. Otherwise an unmatched equality returns unknown and other unsupported conclusions return unsupported. Neither result implies a counterexample. A [test overlay](../../internal/native/native_test.go) replays the overflow witness (255, 1) directly against the original unconditional Go rule. General witness replay still belongs to the source adapter.

### N2 equational reasoning

The [extended search](../../internal/native/extension.go) first tries the original derivation. It then builds a bounded equality graph over existing nodes. Edges include the original reductions, addition or subtraction identities, equality premises and single operations on literals whose results already occur as constants. A backwards search joins the operands through symmetry and transitivity. Matching parent operations with a single differing child can lift the child's equality through nested expressions. The search does not synthesize new expressions or saturate all congruences. Graph traversal has a budget of eight times the certificate step limit.

The producer and cache use `vergo.certificate/v2`. The [wire extension](#native-extension-contracts) preserves v1 for original steps. The native kernel and Lean decoder check the version, operands, scope and final fact independently. Lean reconstructs each equality using the zero lemmas, definitional reduction on closed literals, an explicit equality premise or congruence. Literal folding is restricted to original v1 operations and sorts.

The N0 shop and scalar counts stay unchanged on N2 alone. Run the [additional controls](../../internal/proofbench/inventory/testdata/identity/control_test.go) with `go run -buildvcs=false ./internal/proofbench/inventory ./internal/proofbench/inventory/testdata/identity`. Three previously unknown byte equalities now check, including the nested subtraction. Reversing subtraction still yields a model witness. The [shared extension cases](../../internal/certificate/testcases/extension.go) include malformed controls for both decoders.

### Coverage and cost

The [six scalar rules](../../internal/proofbench/testdata/scalar/scalar_test.go) come from a regenerated L2 plan. The extra control AddZero asks whether x + 0 equals x. The original L5 calculus lacked this identity. N2 checks it. Three scalar rules yielded checked candidates. The comparison and guarded branch have no matching inference rule.

| Goal | Attempt | Search (ns) | Check (ns) | Wall (ns) | Certificate bytes |
|---|---|---:|---:|---:|---:|
| RuleInverse | candidate | 918 | 1752 | 10810 | 72 |
| RuleMax | unsupported | 3061 | — | 7110 | — |
| RuleGuarded | unsupported | 2500 | — | 4773 | — |
| RuleOverflow | witness | 1023 | — | 3502 | — |
| RuleInverse64 | candidate | 1280 | 938 | 5526 | 72 |
| RuleFlip | candidate | 1474 | 896 | 4935 | 72 |
| AddZero | unknown | 2250 | — | 8467 | — |

Times are medians of three runs on a shared Linux amd64 AMD EPYC 9V74 host with Go 1.26.12. Search includes encoding or the model probes. Check runs the independent checker on the same bytes. Wall measures the full dispatcher call including deadline creation, validation and candidate checking. The columns use separate trials. They exclude plan generation and Go replay. Host contention can dominate differences between these small goals.

```sh
go test -count=1 ./internal/native
go test -race ./internal/native
go test ./internal/native -run '^$' -bench BenchmarkNative -benchtime=300ms -count=3
```

## L6 · Replay in Lean

The replay adapter independently decodes the exact certificate and reconstructs the expected theorem from the obligation. Introduce the ordered inputs and assumptions. Translate each step in sequence into a typed Lean proof using the corresponding hypothesis, equality operation or reviewed Boolean or fixed-width lemma. Check each intermediate proposition, premise reference and the final theorem against the reconstructed obligation. Require kernel acceptance and the [axiom audit](../contributor/obligations.md). Bind the lean-replay Check to both the Lean artifact and original native certificate digests. Solving the theorem afresh qualifies only for a lean Check.

Both paths rely on extraction, condition generation and policy enforcement. Native checking trusts the decoder, validator, kernel and Go execution. Replay additionally relies on faithful translation, Lean and the audited environment. Neither establishes the correctness of shared lowering.

### Replaying a certificate

Pass [Adapter.Replay](../../internal/leanengine/replay.go) the planner's request, the original v1 bytes and the certificate digest retained independently by the caller. Keep the inputs stable throughout the call. Allow both engines and supply the remaining deadline. The [decoder](../../internal/leanengine/replay_decode.go) reconstructs each fact and checks reachability independently of L4. The native checker then checks the same bytes. The [renderer](../../internal/leanengine/replay_render.go) emits a typed Lean binding for every instruction, preserving premise sharing. It uses the L3 proposition and the same pinned worker and transitive axiom audit. There is no search fallback.

ReplayCheck pairs the native result with a Lean check. The pair binds the obligation, certificate digest and generated Lean artifact digest. For example, two certificates for the same inverse theorem have different derivations. Their certificate digests must remain distinct even when the theorem is identical. The L3 Check method reruns an independently generated proof. It cannot establish replay. Success on a dependent obligation still leaves its dependencies to the plan evaluator. No result enters a production receipt.

The decoder accepts the L4 format limits. Lean replay additionally requires [L3's input bounds](#l3-implementation-and-comparison), at most 256 nested proof steps and at most 256 KiB for the combined target and proof. Larger artifacts return logic.ErrLimit. Missing, timed out or failed checks leave replay unsatisfied.

### Replay measurements

L4 and the independent decoder agreed on all [35 fixtures](../../internal/certificate/testcases/cases.go). Both rejected 28 mutations. Lean checked all seven valid derivations in both modes. The persistent integration test also replays three certificates produced directly from the scalar Go rules and rejects a damaged intermediate proof of a true theorem and an unauthorized compiler axiom.

Medians of three trials on a shared Linux amd64 host with Go 1.26.12 and Lean 4.22.0. Native measures L4 alone. Prepare measures independent decoding and proof generation. The full replay columns include both checks, worker communication, kernel validation and audit. They exclude adapter setup, source generation and certificate search. Fresh launches a process per proof. Persistent launched once on the first inverse check, which took 3.45 s including startup. Adapter setup took 2.40 s and 2.70 s respectively. Small samples and host contention limit timing comparisons.

| Fixture | Native (µs) | Prepare (µs) | Fresh replay (ms) | Persistent replay (ms) |
|---|---:|---:|---:|---:|
| Inverse | 0.58 | 3.54 | 3619 | 33.06 |
| Inverse64 | 0.65 | 3.42 | 3160 | 32.74 |
| Shared premises | 0.69 | 5.35 | 3268 | 46.26 |
| Double negation | 0.61 | 2.58 | 2845 | 12.45 |
| Second assumption | 0.56 | 2.59 | 2770 | 5.20 |
| First assumption | 0.93 | 3.68 | 2718 | 10.13 |
| Dependent | 0.77 | 3.71 | 3024 | 42.93 |

Run from the repository root with the pinned toolchain on PATH. The ordinary suite runs persistent replay when Lean is available. The opt-in run adds fresh processes and repeats both modes.

```sh
go test -race ./internal/certificate/... ./internal/leanengine ./internal/native
go test -run '^$' -bench '^BenchmarkReplayPreparation$' -benchtime=200ms -count=3 ./internal/leanengine
VERGO_L6=1 go test -count=1 -timeout=12m -v -run '^TestLeanReplay$' ./internal/leanengine
```

## Acceptance tests

- L4 accepts hand-built derivations for every rule. Mutate widths, IDs, hypothesis indices, premise order, final nodes and lengths. Fuzz decoding under bounded resources.
- L5 checks RuleFlip and both inverse widths without Lean. RuleOverflow must never yield accepted evidence. Confirm a witness such as (255,1) against Go before reporting refutation.
- L6 replays every positive fixture. Reject a stale certificate digest, substituted theorem, unauthorized axiom or skipped step, even if the goal is independently provable.

## Engines and evidence

This L0 design applies the [shared contracts](#shared-contracts) to L3 and L7. The [experiment worker](../../internal/proofbench/README.md) measures costs. Its replies have no authority to certify a production claim.

## L3 dispatch and isolation

An engine advertises its protocol and logic versions, supported sorts and operations, artifact formats, resource limits and process modes. The planner intersects these capabilities with the request's allowed engines and required checks. Validate the entire plan first. A valid obligation outside one engine's capabilities may go to another permitted engine. An incomplete plan cannot enter dispatch.

Assign each attempt a unique request ID and bind it to one worker generation and ObligationID. Charge startup, search, checking and retries against the remaining request budget. Track the time spent in each phase separately. Enforce size limits before decoding replies. Accept one response per live request. Reject mismatched IDs, duplicate replies and malformed payloads as invalid. Discard late replies to retired requests.

Use fresh Lean execution as the reference. Enable persistent execution only for reviewed generated inputs in one trust domain. Pin the Lean build, imported module contents, options and environment at startup. Give each worker one request at a time. Start from the same base state and discard all request declarations, options, messages, temporary files and tasks before reuse. Retire a worker if a clean reset cannot be established. Keep authored Lean code in separate fresh processes under the [existing trust assumptions](../contributor/obligations.md). Process isolation alone cannot sandbox executable Lean code.

On cancellation, stop dispatch, revoke outstanding IDs and terminate and reap affected workers. An attempt timeout or crash also retires that worker. A fresh retry needs remaining budget, a live parent request and the same required evidence. Record failures even when another attempt succeeds.

### L3 implementation and comparison

The [experimental adapter](../../internal/leanengine) accepts logic v1 Bool, BV8 and BV64 with all nine L1 operations. It bounds inputs and assumptions to 128 each, nodes to 4,096, cumulative node text and final proposition to 256 KiB each, and reply framing to 4 KiB. Larger goals return unsupported. Production verification still handles its original inputs independently, including authored Lean, loops and effects. This experiment adds no automatic fallback or production receipts.

The planner calls engine.Execute with a validated goal and a deadline. Run generates a closed proposition with ordered Boolean premises and a fixed proof script using simplification and omega. The worker elaborates the goal and proof, adds the exact theorem to the kernel and collects its transitive axioms, including auxiliary declarations. Go applies [the production audit](../../internal/check/check.go). A successful attempt offers the exact proposition and script as a lean.scalar.v1 candidate. Pass Check the independently selected request, candidate and remaining deadline. It verifies the envelope, reconstructs the entire artifact byte for byte and repeats Lean execution before binding the result to the goal, artifact digest, Lean build, environment digest, evidence policy and audit. This covers a single Lean obligation. It supplies neither native certificate replay nor source evidence.

Adapter creation resolves Lean 4.22.0 at its release commit, hashes the version, worker source and installed .olean paths and contents, and compiles the embedded [worker](../../internal/leanengine/Worker.lean) in a private directory. Both modes require an immutable, trusted installation. The fingerprint identifies the observed inputs and does not authenticate the installation. Only the pinned executable and private import path participate in worker execution. The generated vocabulary excludes caller names and arbitrary tactics. Fresh launches once per exchange. Persistent serializes exchanges and reconstructs a synchronous elaborator state from the same base environment each time. Worker startup counts against the request budget. The token covers the request ID, obligation ID and a monotonically increasing exchange number across worker restarts. Cancellation, crash, malformed replies, stale tokens and rejected audits retire the worker. The next live request starts another process. The adapter never retries a failed check.

Run the [scalar tests](../../internal/leanengine/corpus_test.go) separately from the [production module and fallback comparison](../../internal/proofbench/modules/README.md). The latter includes the legacy baseline on ten rules and measures actual generated modules with fresh processes and reuse within a rule.

```sh
go test -race ./internal/leanengine
VERGO_L3=1 go test -count=1 -timeout=20m -v ./internal/leanengine
```

#### Scalar measurements

Go 1.26.12, Lean 4.22.0, Linux amd64 on a shared host. The table shows milliseconds per rule. First is the first search for each rule. Only the first persistent RuleFlip includes cold process startup. Warm is the median of the two later searches, reversing order between passes. Replay is the median separate Check over those same two passes. Fresh always starts another process. Times include launch and cleanup but exclude adapter preparation, L2 generation and plan validation. Each attempt and replay share a 90-second end-to-end deadline.

Preparation took 2.47 s for fresh and 4.09 s for persistent. The environment digests matched. The opt-in test also logs launch, tactic and kernel plus audit intervals for every replay. Fresh warm replay included 2.82–3.45 s of launch time across rule medians. Persistent warm replay launched no processes.

| Rule | Fresh first | Fresh warm | Fresh replay | Persistent first | Persistent warm | Persistent replay |
|---|---:|---:|---:|---:|---:|---:|
| RuleInverse | 5479 | 3929 | 3204 | 38 | 40 | 33 |
| RuleMax | 4971 | 4593 | 3752 | 60 | 92 | 62 |
| RuleGuarded | 3554 | 4183 | 3715 | 355 | 189 | 345 |
| RuleOverflow | 3038 | 3152 | — | 184 | 19 | — |
| RuleInverse64 | 3470 | 3433 | 2979 | 45 | 46 | 40 |
| RuleFlip | 2725 | 3841 | 3173 | 3372 | 18 | 13 |

Both modes checked five rules on every pass. Overflow was unknown on all six searches, so there was no artifact to replay. The legacy workflow proved the same five and confirmed a Go counterexample for overflow. Both modes rejected the prior theorem as a proof in a new request, failed without a needed assumption and rejected the compiler axiom of a test-only native decision. The benchmark is a small controlled comparison. Keep production verification authoritative.

## Acceptance and fallback

The trusted adapter reconstructs the expected goal from the validated obligation. For Lean it checks the exact declaration and applies Vergo's [axiom audit](../../internal/check/check.go). The current allowlist contains only `propext`, `Classical.choice` and `Quot.sound`. Reject any additional compiler or solver axiom, even if the benchmark worker accepts the declaration. An engine's success string cannot supply a Check.

| Observation | Policy evaluator action |
|---|---|
| Candidate | Check its artifact. Reject a wrong proposition, invalid derivation or failed audit as invalid. |
| Witness | Validate the assignment and replay it against the Go rule under its preconditions. Only confirmed source failure supports refuted. An unconfirmed witness leaves the result unresolved. |
| Unsupported, unknown, timeout or operational error | Try an eligible alternative while permitted. Missing evidence leaves the result unresolved. |
| Cancelled | Stop and leave unfinished work unresolved. |
| Conflicting evidence or invalid input | Mark invalid and preserve the diagnostics. A retry cannot mask it. |

Apply invalidity before accepting any verdict. A confirmed counterexample defeats the affected source claim. Otherwise require the requested checks for every root and dependency. For example, a native certificate and an independent Lean proof satisfy both. They leave replay unresolved until Lean checks the derivation bound to that certificate's digest.

## L7 reuse and receipts

Regenerate the plan from stable current sources and approved contracts. Index candidate artifacts by ObligationID and format version. Compare canonical content before reuse, including dependency IDs. A change to an assumption, semantics version, width or dependency invalidates the affected node and its ancestors. A rename may preserve the logical content. Rebind provenance and source evidence even on a hit.

Treat stored artifacts as inputs to fresh checking. Recompute their digests and check them against the current obligation, checker build, policy and environment. Never accept a cached verdict alone. Pin Lean imports and audit configuration. The [compiled library cache](../../internal/check/cache.go) remains trusted because Lean loads compiled modules without rechecking them. Keep its writers under reviewer control.

The [current receipt reader](../../cmd/vergo/verify.go) binds a model proof to build inputs, Lean version, rendering and module hashes including Audit. [Status](../modules.md) reconstructs deterministic fields without authenticating a past run. Preserve that distinction. A future versioned record must carry the plan, source binding, attempts, Checks and Decision. Keep native results separate from legacy `model_proved` and return-coverage claims. CI must perform fresh verification.

### Incremental scalar verification

[Verify](../../internal/incremental/verify.go) generates a scalar plan, checks each distinct root and transitive dependency once per required engine path, then validates the plan against source again. Hold the selection, reviewed contracts, source and trusted Lean installation stable throughout. The shared budget includes both Go package loads, which may return after the deadline. Only a nil error with a checked decision establishes the experimental plan. An unconfirmed witness leaves it unresolved.

Set `Options.CacheDir` to a private directory managed by the caller or leave it empty for a clean run. The [cache](../../internal/incremental/cache.go) stores only individual checked candidates, even when another obligation remains open. It compares the canonical goal and format, bounds each payload to 1 MiB and verifies its digest. Corrupt entries invalidate the run. Remove the damaged entry or run clean to diagnose it.

`Evidence.Reused` counts a search avoided. Every candidate still passes through the [current checker](../../internal/incremental/evidence.go). The `both` policy requires separate native and Lean checks. Replay sends the exact native certificate through the Lean replay adapter even on a hit. The native checker version is a manually maintained diagnostic label. No stored build label grants proof credit. This experiment writes no production receipts.

Run the [edit comparison](../../internal/incremental/edits_test.go) with Go 1.26.12 and Lean 4.22.0.

```sh
VERGO_L7=1 go test -count=1 -v ./internal/incremental -run '^(TestSourceEdits|TestLeanEdits)$'
```

Native and persistent Lean agreed with their respective clean runs on decisions, current provenance and accepted claims. The table gives persistent Lean wall times in milliseconds on a shared Linux amd64 host. Each column reports medians over three trials after a discarded warmup pair. Each trial starts with an empty directory and alternates clean and incremental order across revisions. Times include generation, checking, cache I/O and final source validation. They exclude edits and adapter preparation.

| Revision | Searches avoided | Claims checked | Decision | Clean ms | Incremental ms |
|---|---:|---:|---|---:|---:|
| Initial | 0 | 2 | Checked | 1564 | 1511 |
| Edit unused helper | 2 | 2 | Checked | 1563 | 1540 |
| Rename and move rule | 2 | 2 | Checked | 1800 | 1498 |
| Change addition to subtraction in callee | 1 | 1 | Unresolved | 1506 | 2030 |

The last edit broke the inverse rule. Native returned a witness and Lean returned unknown. Only the independent Boolean rule retained a usable candidate. Skipping candidate generation saved work but showed no consistent wall-time improvement. Lean still elaborates the regenerated proof text and audits the declaration on each hit.

## Release tests

- Compare fresh and persistent execution on identical modules and policies, including failed proofs, fallback and forbidden axioms. Reverse request order and test a declaration that would only succeed if state leaked.
- Interrupt one request and inject its delayed response during the next. Require a clean worker and no credit from the old response.
- Mutate a dependency, target width, source manifest, certificate, checker build and audit policy separately. Verify invalidation or fresh checking and reject attempts to satisfy replay with an unrelated proof.


## L8 service rules

The [service experiment](../../internal/proofbench/service) covers the four service rules in the [pilot corpus](../../internal/proofbench/corpus.json). It answers two questions. Do the rules hold universally in these hand-written Lean models? Do the models reproduce the observations of compiled Go on the selected inputs? Both checks passed. Agreement on samples cannot prove that the models faithfully translate Go.

The [review gate](../../internal/proofbench/service/review.go) binds the exact bytes of shop.go and shop_test.go. The driver copies those same bytes into an isolated Go module with a [test harness](../../internal/proofbench/service/testdata/probes_test.go). Other files in the shop package are outside this experiment. A changed snapshot is unsupported until reviewed, even for unrelated edits. Eleven controls exercise this guard, including changes to initialization, comparisons, aliasing, mutation, nil handling, range exits, indexing and short-circuiting. This is a conservative source check. It does not infer effects from syntax.

### Storage and range obligations

- [State](../../internal/proofbench/service/State.lean) uses all 64 bits of Go int on linux/amd64, including unnamed states. The value receiver cannot change caller storage.
- [Withdraw](../../internal/proofbench/service/Withdraw.lean) allocates a fresh non-nil account distinct from every existing address. A read through an equal address sees the same cell. Both rejection paths preserve the heap. Success writes only the receiver and requires a positive signed amount no greater than the signed balance. The proof checks that subtraction cannot overflow, every pre-existing account is unchanged and the original rule holds, including for negative starting balances. Only error nilness is observed.
- The [slice projection](../../internal/proofbench/service/testdata/View.lean) uses one immutable backing object per call. A nil slice has no backing. Offset, length and capacity are natural numbers. Reject length above capacity or offset plus capacity beyond the backing length before projecting a list. The [view proof](../../internal/proofbench/service/testdata/ViewAudit.lean) establishes rejection and exact length and contents on success. Nil and allocated empty slices yield the same observations for these rules. Overlapping views may share a backing because there are no writes. Go probes check the full backing after each call, including hidden elements.
- [Sum](../../internal/proofbench/service/Sum.lean) starts with zero and the full slice. The accumulator plus the sum of the unread suffix equals the original sum modulo 2⁶⁴. Moving the head into the accumulator preserves the invariant. At exit the suffix is empty and the accumulator gives the result.
- [Contains](../../internal/proofbench/service/Contains.lean) starts with the full slice. Membership in the unread suffix is equivalent to membership in the original slice. A miss preserves that equivalence. A hit justifies early return, and an empty suffix justifies failure. The rule reads element zero only on the nonempty path. Go strings are byte lists, including invalid UTF-8 and embedded NULs.

Both loops read only a nonempty suffix and strictly decrease its length on every continuing step. The Lean kernel checks the universal theorems and concrete equalities. Each feature's `checked` theorem and the shared slice theorem undergo the existing axiom audit.

### N5 structured storage

The [storage model](../../internal/structured/view.go) associates views with an explicit allocation, offset, length and capacity. Copying an array creates independent storage. Copying a slice keeps the backing identity. Bounds and writable locations are checked before a transition. The symbolic receiver model checks each of the three Withdraw exits, including preservation of untouched fields. Range obligations cover non-nil storage, physical bounds and non-wrapping arithmetic at both 32 and 64 bits.

The shop controls compare 9 State and 81 Withdraw cases with compiled Go, the core interpreter and audited Lean. These are finite comparisons. Overlap and array copy tests exercise the view model directly. The implementation covers flat layouts and the reviewed receiver paths. Arbitrary heaps, pointer graphs and general source lowering stay outside the scalar receipt boundary.

### N6 read-only range induction

The [induction checker](../../internal/induction/plan.go) reconstructs two exact core programs. Sum preserves the accumulator plus the unread suffix sum modulo 2^64. Contains preserves membership across misses and proves a hit on early return, with Go string equality over bytes. Every continuing edge reduces the number of unread elements by one. Only a single read-only slice is admitted. Mutations, alias inputs, reordered phases, missing frame dependencies and alternate exits fail closed.

A successful schema check leaves three range obligations and the matching pinned Lean theorem to discharge. No arbitrary invariant synthesis or scalar receipt is implied. Tests cover 32-bit and 64-bit patterns, plus 24 Sum and 120 Contains observations across compiled Go, interpreted IR and audited Lean.

### Coverage and costs

Run on linux/amd64 with Lean 4.22.0. Setting the flag makes a missing Lean installation an error. With Lean on PATH the comparison also runs in the normal suite.

```sh
VERGO_L8=1 go test -count=1 -v ./internal/proofbench/service
```

One Go 1.26.12 run on a shared host matched all 234 observations. The shared Go test build took 634 ms and the separate slice audit took 535 ms. Per-row Go time includes starting the compiled test process and emitting observations. Lean time includes a fresh process, the universal proof, concrete comparisons and audit. These timings measure different workloads.

| Rule | Observations | Go ms | Lean ms | Counterexample to a stronger or altered claim | Remaining gap |
|---|---:|---:|---:|---|---|
| RuleClosedNotEditable | 9 | 2.8 | 348 | Closed cannot be edited | Other target widths |
| RuleWithdrawNeverNegative | 81 | 2.6 | 1410 | Withdrawing 1 from 1 leaves zero | Nil receivers, escaping pointers and error identity |
| RuleSumEmpty | 24 | 3.7 | 890 | MaxUint64 plus 1 sums to zero on a nonempty slice | Writes through shared backing and append |
| RuleContainsFirst | 120 | 3.5 | 2762 | A match can occur after the first element | Mutable aliases, string transformations and general early exits |

These counterexamples leave all four original rules intact. Logic v1 still rejects effects outside its scalar fragment. General source lowering, versioned storage obligations and engine support require a separate review before admitting these features to incremental plans. No service observation, model theorem or timing creates a production receipt.

## N0 native coverage inventory

Run from the repository root. Supply one or more package directories to replace both defaults. Each directory selects its current package. Use a native target and the intended Go toolchain.

```sh
go run -buildvcs=false ./internal/proofbench/inventory > /tmp/vergo-inventory.json
```

The [inventory](../../internal/proofbench/inventory) loads each corpus once with workspace mode disabled for standalone modules. Each discovered rule gets its own pass through the condition generator with no supplied contracts. A blocked rule stays in the denominator. Package discovery errors, empty selections and invalid evidence fail the command. No partial report is written on those failures.

In schema `vergo.native-inventory/v1`, compare rows by package, name and location. Status comes from Go discovery. A blocked outcome records the first failed gate and a diagnostic. Lowered rules carry a canonical goal ID. Checked counts an independently rechecked native certificate for that goal. Witness means a model assignment that still needs source replay. Unknown, unsupported, timeout and engine errors remain distinct. The inventory issues no receipts. DiscoverNS measures shared loading, LowerNS includes generation, EngineNS includes dispatch and producer checks, and RecheckNS measures the independent kernel call. Zero also denotes stages not reached. Compare counts separately from volatile costs.

Baseline on 9628b3f, Go 1.26.12, linux/amd64. All 661 shop rules were ready in core. None reached search. First blockers were the total scalar or implicit assumption gate (638), inputs (14), control flow, effects or signature shape (7), signature matching (1) and operation (1). All six scalar controls lowered, yielding three checked goals, two unsupported attempts and one overflow witness. Counts describe this snapshot and may change as inputs evolve.

## Native extension contracts

N1 and N2 evolve independently. These reserved tags define their interface. Parsers must reject extensions until implemented. The canonical obligation and certificate version fields are independent. Old goals and old derivations retain their bytes. Neither extension adds assumptions, effects or receipt authority.

- [N1 vocabulary](../../internal/logic/extension.go). Use logic and semantics versions (2,2) exactly when a canonical node or input uses an extended opcode or sort. Otherwise keep (1,1). Encode new word constants at their exact width, big endian. Signed values use the low bits of the two's complement representation. Target-sized integers resolve from the plan width. Comparisons, widening conversions and right shifts use operand signedness. Shifts require an unsigned count, with no masking of large counts. Reject partial operations and unmodeled short-circuit effects. Preserve operand order. The evaluator, Lean proposition and Go comparisons must agree.
- [N2 vocabulary](../../internal/certificate/format/extension.go). Use certificate version 2 exactly when an extension occurs. Keep existing framing and limits. Identity(a) removes a literal zero from addition or the right of subtraction. Fold(a,b) compares a single v1 operation on literal operands to a same-sort literal. HypEq(a) derives the ordered operands of an equality assumption by index. Congr(a,b) requires identical operator, sort, payload and arity, with exactly one changed operand justified in order by the immediately preceding equality. Fold and Congr take two indices. All new steps derive equality. Retain the exact final goal, reachability and independent replay requirements.
- Check each extension against the N0 inventory. Test malformed encodings and adversarial references. Producers may return unknown on bounded search exhaustion. Unsupported semantics cannot authorize a check. A replay must reconstruct each inference without calling the Go checker as its decoder.

## Native proof paths

[Proofpath](../../internal/proofpath/path.go) binds additional calculi to the existing expected obligation. Version 3 carries a branch derivation and 4 a propositional proof. The final header field counts payload bytes. Retain the certificate byte ceiling. Each calculus owns a bounded parser, explicitly checks leaves and rejects unused proof data. Replay requires reconstruction of that same derivation. A calculus without replay support cannot satisfy replay policy. A returned assignment must falsify the original implication and remains a model witness until Go reproduction.

For structured and inductive claims, keep storage identity distinct from values. Bind an ordered set of required scalar checks to the source operation. Require non-nil, bounds, alias and frame checks before effects and preserve the pre-state for simultaneous assignment. Unsupported effects block the entire selection. Loop claims require initialization, preservation, safe reads and writes, every exit, and strict decrease on each continuing edge. No path may import a sibling hypothesis or treat a dependency as a premise. Keep these model experiments separate from source receipts until a reviewed source interface exists.

### N3 branch proofs

[Branch search](../../internal/branch) splits a conditional result or comparison operand, visits both arms and checks every leaf against only its own path and the goal assumptions. Each preorder record is a byte tag and a big-endian 32-bit operand. A split names the conditional, with true then false subtrees. Leaves justify truth, reflexivity, a local fact, ordered comparison or an unsigned no-wrap addition under the matched guard. Removing the guard preserves the overflow witness. A signed comparison uses signed order and cannot justify the unsigned addition lemma.

The checker limits the tree to 255 records, depth 32 and 128 initial premises. [Lean replay](../../internal/leanengine/branch.go) reconstructs the cases, motives and leaf justifications from the derivation. The scalar corpus now checks five certificates and produces a model witness for overflow. Max and Guarded each use 15 bytes plus 58 bytes of framing. Run the targeted corpus and replay tests with `go test -count=1 ./internal/branch ./internal/native ./internal/leanengine`.

### N4 bounded bit-vector proofs

After cheaper proof paths, [bitproof](../../internal/bitproof/blast.go) translates scalar operations into Boolean gates over interleaved low-to-high input bits. A reduced ordered decision diagram supplies a v4 proof. The Go checker rebuilds the negated implication from the canonical goal and reconstructs each conjunction by Shannon expansion. Trust includes the shared bit translation, reduction rules and checker. Solver success alone earns no credit. A satisfying assignment must also falsify the original goal under its assumptions in the word evaluator.

Bounds are 512 input bits, 4096 nodes and 2^20 work units. Exhaustion yields no proof. Exact Lean replay excludes v4. Both mode still requires a separate Lean proof. The small-domain tests compare 18 operations on every byte pair. For XOR involution, sample checker medians were 15.58 µs for 608 payload bytes at 8 bits and 111.01 µs for 4640 at 64 bits, plus 58 bytes of framing in each case.

With N1 through N4, 10 of 661 shop rules lower. Seven check, two remain unknown and one has a model witness. The remaining 651 are blocked before search. Five scalar controls check and one has a witness. These are experimental results without production proof credit.

## Scalar rollout boundary

The opt-in scalar path requires an explicit policy. Native checks Go derivations, Lean checks independently, both requires the two checks and replay requires the exact derivation. Missing evidence leaves the plan unresolved. The regular verification and status commands never consume scalar receipts. Only freshly checked complete plans produce scalar records. The receipt includes a hash of the running checker executable, the Go test graph, target and toolchain, selection, semantic manifest, ordered roots, claim identities and origins, policy, artifact identities and applicable Lean environment and audit. Claim IDs cover assumptions and dependencies. Persist no witness as a success. A false source verdict requires an explicit trusted Go execution on an unconditional root.

A process-local analysis session may retain immutable plans, keyed by the current test graph, absolute selection, target and reviewed contract bytes. Each call must enumerate current inputs before and after checking, reject drift, recheck every candidate with the current policy and preserve all roots and origins. Never deserialize a cached plan from an untrusted directory. A change to an imported package invalidates each selecting plan that uses it. The artifact cache still operates at individual obligation granularity.

### N8 analysis sessions

A [session](../../internal/incremental/session.go) retains up to four validated plans in insertion order. Each key binds one selected test graph, selection and reviewed predicates. An edit outside that graph need not invalidate the plan. An imported helper change regenerates the plan, while unaffected obligation artifacts remain eligible for rechecking. No session survives process exit. Hold the checkout stable during a request. Before and after snapshots detect drift but cannot rule out a transient change restored between reads.

Run `VERGO_N8=1 go test -count=1 -v -run '^TestSessionEdits$' ./internal/incremental`. One shared Linux amd64 host running Go 1.26.12 produced these elapsed milliseconds. These single observations illustrate avoided work and variability.

| Edit | Session ms | Clean ms | Reused plan | Rechecked artifacts |
| --- | ---: | ---: | --- | ---: |
| Cold | 3393 | 3434 | No | 0 |
| Unchanged | 384 | 7034 | Yes | 2 |
| Unrelated package | 866 | 6157 | Yes | 2 |
| Rule rename | 3968 | 4613 | No | 2 |
| Imported helper | 3666 | 2953 | No | 1 |
| Unchanged after edit | 581 | 4153 | Yes | 1 |

All paired verdicts and provenance matched. Changing the helper left one rule unresolved. Go process allocation deltas were about 60–61 MB on hits and 730–732 MB on misses and clean runs. Those figures exclude subprocesses and do not measure resident memory.

### Shared proof paths and promotion criteria

The native and modular pilots share the typed program, [logical builder](../../internal/condition/lower.go), canonical claims and [artifact checks](../../internal/incremental/verify.go). The following paths still make independent choices. Keep the acceptance conditions visible when sharing more code.

| Boundary | Current behavior | Consolidation and regression check |
|---|---|---|
| Argument lowering | `scalarSort` resolves signedness and target width. [Modular frames](../../internal/condition/implementation.go) allocate inputs through a separate switch limited to bool, uint8 and uint64. | Use one representation mapping behind the explicit contract allowlist. Exercise signed high bits, 386 and amd64 widths and rejection of unsupported contracts. |
| Closure traversal | `checkPlan` follows dependencies from selected roots. [checkModular](../../internal/incremental/modular.go) walks all entries in dependency order. [auditEntries](../../internal/modaudit/audit_modular.go) does a third walk with a separate Lean adapter and per-claim deadlines. | Share canonical lookup, deduplication and origin retention. Preserve the requested root set, total versus per-claim deadlines and policy. Test missing dependencies, duplicate origins and forged cache entries. |
| Source freshness | [Scalar sessions](../../internal/incremental/session.go) compare graph snapshots before and after checking. Modular cache reuse requires a regenerated plan and binding. [CLI summaries](../../internal/modaudit/summary.go) validate the current plan before auditing local claims and bridges. | Require a stable source snapshot across discovery, checking and publication. Exercise edits that add a caller without changing a declaration. A transient edit restored between snapshots is outside the present guarantee. |

Promotion would require all of the following for an explicitly named subset.

1. Bind each supported source construct to a reviewed translation and audit the assumptions. Compare Go, the executable model and checked claims on positive and deliberately false cases. Include aliasing, panics and target widths. Any newly accepted false claim stops promotion.
2. Require complete evidence for the selected policy. In particular, exercise replay rejection for unsupported bit-vector formats and independent Lean checking for both mode. Reject conflicts, missing roots, stale builds and malformed artifacts. Test fresh and reused paths after a timeout.
3. For contracts require witnessed domains, a complete selection with explicit exported boundaries, and coverage of each reached requirement and unsafe operation claimed by the result. Review the connection between each summary bridge, the callee implementation and the caller substitution. Keep the [loop and storage models](../modular-contracts.md#loop-and-storage-models) separate until source correspondence and frame preservation are checked.
4. Define and test production receipt issuance, freshness and revocation for that subset. Require agreement on the pinned regression corpus with no lost proofs or hidden assumptions before changing defaults. No experimental record can currently be imported as a production receipt.

### Cross-engine coverage

The following observations use the source at [#483](https://github.com/nickethier/vergo/pull/483) with the comparison protocol in [testing and CI](../testing-and-ci.md#comparing-verification-changes). One shared Linux amd64 host ran Go 1.26.12 and Lean 4.22.0 with `GOMAXPROCS=3` and `GOFLAGS=-buildvcs=false`. Timings include contention and use an existing Go build cache. These are diagnostic samples. They do not estimate cold installation cost or justify a speedup claim.

| Native inventory | Ready | Lowered | Checked | Unknown | Model witness | Blocked |
|---|---:|---:|---:|---:|---:|---:|
| Shop | 661 | 10 | 7 | 2 | 1 | 651 |
| Scalar controls | 6 | 6 | 5 | 0 | 1 | 0 |

Run `go run ./internal/proofbench/inventory`. Each lowered goal has a one-second engine budget. Shop discovery took 157.0 s, the sum of goal preparation times was 4.49 s, native engine calls took 148 ms and independent certificate rechecks took 4.54 ms. The two unknowns hit resource limits in RuleShelfSlotsDiffer and RuleChecksumSeesByte. An independent temporary Go test confirmed the witness `!RuleRangeKeepsOrder(0, 1)`. [RangeOrder](../../testdata/rules/shop/ranges.go) normalizes that direction to zero. Inventory alone does not confirm a source violation.

The [scalar admission check](../../internal/condition/plan.go) accounts for 638 blocks. This category combines failure of the total scalar predicate with the presence of model assumptions. The other blocks comprise five operations, four inputs, three checks and one signature. Split those 638 by effect and assumption before prioritizing new translations. More proof search cannot reach them.

Run `VERGO_L8=1 go test -count=1 -v ./internal/proofbench/service` for the separate structured controls. All 234 Go observations matched the reviewed Lean models. State, Withdraw, Sum and Contains contributed 9, 81, 24 and 120 observations respectively. Only RuleClosedNotEditable also checked through scalar inventory. Do not add these four models to the scalar total. The comparison uses reviewed source snapshots, frame checks and induction schemas, without establishing an automatic source lowering for the other three.

The five true scalar controls can be checked as a single batch with the following command. Run each policy in a fresh process and preserve timeouts. The budget applies to the whole plan.

```sh
go build -o /tmp/vergo ./cmd/vergo
for policy in native lean both replay; do
    /tmp/vergo prove --json -policy "$policy" \
        -run '^Rule(Inverse|Max|Guarded|Inverse64|Flip)$' ./internal/proofbench/testdata/scalar
done
```

With the default two-minute budget and no artifact directory, native checked all five in 11.95 s, independent Lean in 46.67 s and Lean replay of the native proofs in 89.68 s. The combined policy reached its deadline at RuleInverse after 120.83 s of process wall time. A second attempt with GOMAXPROCS=2 ended after 120.18 s with a killed worker build. Neither run supplied combined-policy evidence. Repeat under controlled load to isolate worker startup from proof search.

Production `vergo verify ./internal/proofbench/testdata/scalar --json` with a fresh VERGO_HOME proved all five true rules and found the broken RuleOverflow in 188.86 s overall. Its budget is per rule and the run includes input sampling, so the elapsed time is not directly comparable with the five-rule batches. On this trusted fixture, `vergo prove --json -policy native -confirm-go -run '^RuleOverflow$' ./internal/proofbench/testdata/scalar` reproduced the violation at (255, 1) in Go. Both negative-control commands exited unsuccessfully as expected.

For N8 the [session edit test](../../internal/incremental/session_test.go) checked six edits against fresh analysis. The unchanged selection reused its plan and rechecked two artifacts in 1.68 s, versus 19.28 s for a clean call. Editing an imported helper regenerated the plan, reused one artifact and left one rule unresolved in both paths.

The [modular edit comparison](../modular-contracts.md#incremental-evidence-and-production-review) exercised seven paired inputs under the Lean policy. Warm unchanged verification took 1.52 s without the cache and 0.92 s with it. An unrelated edit took 0.99 s and 1.04 s respectively. Both hits rechecked four candidates. Target, declaration style, callee and predicate changes all missed. The latter two remained unresolved in both paths. A forged caller artifact failed validation.

For `verify --contracts --safety ./internal/condition/testdata/divsafe`, both operation checks verified in 21.31 s. Implementation and caller status stayed unchecked. The [quota summary command](../modular-contracts.md#using-the-pilot) generated six local claims and four bridges. A killed worker build left both implementation and callers unproved after 108.08 s. Generating the bridges alone earns no credit.
