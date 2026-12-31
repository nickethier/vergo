# Engine execution and evidence

This L0 design applies the [shared contracts](logical-contracts.md) to L3 and L7. The [experiment worker](../internal/proofbench/README.md) measures costs. Its replies have no authority to certify a production claim.

## L3 dispatch and isolation

An engine advertises its protocol and logic versions, supported sorts and operations, artifact formats, resource limits and process modes. The planner intersects these capabilities with the request's allowed engines and required checks. Validate the entire plan first. A valid obligation outside one engine's capabilities may go to another permitted engine. An incomplete plan cannot enter dispatch.

Assign each attempt a unique request ID and bind it to one worker generation and ObligationID. Charge startup, search, checking and retries against the remaining request budget. Track the time spent in each phase separately. Enforce size limits before decoding replies. Accept one response per live request. Reject mismatched IDs, duplicate replies and malformed payloads as invalid. Discard late replies to retired requests.

Use fresh Lean execution as the reference. Enable persistent execution only for reviewed generated inputs in one trust domain. Pin the Lean build, imported module contents, options and environment at startup. Give each worker one request at a time. Start from the same base state and discard all request declarations, options, messages, temporary files and tasks before reuse. Retire a worker if a clean reset cannot be established. Keep authored Lean code in separate fresh processes under the [existing trust assumptions](obligations.md). Process isolation alone cannot sandbox executable Lean code.

On cancellation, stop dispatch, revoke outstanding IDs and terminate and reap affected workers. An attempt timeout or crash also retires that worker. A fresh retry needs remaining budget, a live parent request and the same required evidence. Record failures even when another attempt succeeds.

## Acceptance and fallback

The trusted adapter reconstructs the expected goal from the validated obligation. For Lean it checks the exact declaration and applies Vergo's [axiom audit](../internal/check/check.go). The current allowlist contains only `propext`, `Classical.choice` and `Quot.sound`. Reject any additional compiler or solver axiom, even if the benchmark worker accepts the declaration. An engine's success string cannot supply a Check.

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

Treat stored artifacts as inputs to fresh checking. Recompute their digests and check them against the current obligation, checker build, policy and environment. Never accept a cached verdict alone. Pin Lean imports and audit configuration. The [compiled library cache](../internal/check/cache.go) remains trusted because Lean loads compiled modules without rechecking them. Keep its writers under reviewer control.

The [current receipt reader](../cmd/vergo/verify.go) binds a model proof to build inputs, Lean version, rendering and module hashes including Audit. [Status](modules.md) reconstructs deterministic fields without authenticating a past run. Preserve that distinction. A future versioned record must carry the plan, source binding, attempts, Checks and Decision. Keep native results separate from legacy `model_proved` and return-coverage claims. CI must perform fresh verification.

## Release tests

- Compare fresh and persistent execution on identical modules and policies, including failed proofs, fallback and forbidden axioms. Reverse request order and test a declaration that would only succeed if state leaked.
- Interrupt one request and inject its delayed response during the next. Require a clean worker and no credit from the old response.
- Mutate a dependency, target width, source manifest, certificate, checker build and audit policy separately. Verify invalidation or fresh checking and reject attempts to satisfy replay with an unrelated proof.
