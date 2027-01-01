# L0 shared verification contracts
Historical, not current behavior.

Design v1 governs the logical IR track. These are internal responsibilities and invariants. The [production trust boundary](../../contributor/obligations.md) remains in force. L0 adds no runtime API, receipt format, command or trusted inference rule.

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

The [internal engine package](../../../internal/engine) implements the request and attempt boundary. A planner validates the source plan, supplies an independent goal and allocates a unique ID per attempt. Call engine.Execute with a live context, remaining time and one permitted engine. Implementations must observe the derived deadline and finish cleanup before returning. The dispatcher rejects malformed replies separately from operational failures and discards late results. It checks a witness against the implication on that assignment. Source replay remains mandatory.

Allowed engines constrain dispatch. Required evidence constrains later acceptance. A candidate alone satisfies no policy, even when the producing engine also ran a checker. Keep any audited result separately bound to that exact artifact, goal and environment. Neither engine may report plan success.
