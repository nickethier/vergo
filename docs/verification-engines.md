# Engine execution and evidence

This L0 design applies the [shared contracts](logical-contracts.md) to L3 and L7. The [experiment worker](../internal/proofbench/README.md) measures costs. Its replies have no authority to certify a production claim.

## L3 dispatch and isolation

An engine advertises its protocol and logic versions, supported sorts and operations, artifact formats, resource limits and process modes. The planner intersects these capabilities with the request's allowed engines and required checks. Validate the entire plan first. A valid obligation outside one engine's capabilities may go to another permitted engine. An incomplete plan cannot enter dispatch.

Assign each attempt a unique request ID and bind it to one worker generation and ObligationID. Charge startup, search, checking and retries against the remaining request budget. Track the time spent in each phase separately. Enforce size limits before decoding replies. Accept one response per live request. Reject mismatched IDs, duplicate replies and malformed payloads as invalid. Discard late replies to retired requests.

Use fresh Lean execution as the reference. Enable persistent execution only for reviewed generated inputs in one trust domain. Pin the Lean build, imported module contents, options and environment at startup. Give each worker one request at a time. Start from the same base state and discard all request declarations, options, messages, temporary files and tasks before reuse. Retire a worker if a clean reset cannot be established. Keep authored Lean code in separate fresh processes under the [existing trust assumptions](obligations.md). Process isolation alone cannot sandbox executable Lean code.

On cancellation, stop dispatch, revoke outstanding IDs and terminate and reap affected workers. An attempt timeout or crash also retires that worker. A fresh retry needs remaining budget, a live parent request and the same required evidence. Record failures even when another attempt succeeds.

### L3 implementation and comparison

The [experimental adapter](../internal/leanengine) accepts logic v1 Bool, BV8 and BV64 with all nine L1 operations. It bounds inputs and assumptions to 128 each, nodes to 4,096, cumulative node text and final proposition to 256 KiB each, and reply framing to 4 KiB. Larger goals return unsupported. Production verification still handles its original inputs independently, including authored Lean, loops and effects. This experiment adds no automatic fallback or production receipts.

The planner calls engine.Execute with a validated goal and a deadline. Run generates a closed proposition with ordered Boolean premises and a fixed proof script using simplification and omega. The worker elaborates the goal and proof, adds the exact theorem to the kernel and collects its transitive axioms, including auxiliary declarations. Go applies [the production audit](../internal/check/check.go). A successful attempt offers the exact proposition and script as a lean.scalar.v1 candidate. Pass Check the independently selected request, candidate and remaining deadline. It verifies the envelope, reconstructs the entire artifact byte for byte and repeats Lean execution before binding the result to the goal, artifact digest, Lean build, environment digest, evidence policy and audit. This covers a single Lean obligation. It supplies neither native certificate replay nor source evidence.

Adapter creation resolves Lean 4.22.0 at its release commit, hashes the version, worker source and installed .olean paths and contents, and compiles the embedded [worker](../internal/leanengine/Worker.lean) in a private directory. Both modes require an immutable, trusted installation. The fingerprint identifies the observed inputs and does not authenticate the installation. Only the pinned executable and private import path participate in worker execution. The generated vocabulary excludes caller names and arbitrary tactics. Fresh launches once per exchange. Persistent serializes exchanges and reconstructs a synchronous elaborator state from the same base environment each time. Worker startup counts against the request budget. The token covers the request ID, obligation ID and a monotonically increasing exchange number across worker restarts. Cancellation, crash, malformed replies, stale tokens and rejected audits retire the worker. The next live request starts another process. The adapter never retries a failed check.

Run the [scalar tests](../internal/leanengine/corpus_test.go) separately from the [production module and fallback comparison](../internal/proofbench/modules/README.md). The latter includes the legacy baseline on ten rules and measures actual generated modules with fresh processes and reuse within a rule.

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

### Incremental scalar verification

[Verify](../internal/incremental/verify.go) generates a scalar plan, checks each distinct root and transitive dependency once per required engine path, then validates the plan against source again. Hold the selection, reviewed contracts, source and trusted Lean installation stable throughout. The shared budget includes both Go package loads, which may return after the deadline. Only a nil error with a checked decision establishes the experimental plan. An unconfirmed witness leaves it unresolved.

Set `Options.CacheDir` to a private directory managed by the caller or leave it empty for a clean run. The [cache](../internal/incremental/cache.go) stores only individual checked candidates, even when another obligation remains open. It compares the canonical goal and format, bounds each payload to 1 MiB and verifies its digest. Corrupt entries invalidate the run. Remove the damaged entry or run clean to diagnose it.

`Evidence.Reused` counts a search avoided. Every candidate still passes through the [current checker](../internal/incremental/evidence.go). The `both` policy requires separate native and Lean checks. Replay sends the exact native certificate through the Lean replay adapter even on a hit. The native checker version is a manually maintained diagnostic label. No stored build label grants proof credit. This experiment writes no production receipts.

Run the [edit comparison](../internal/incremental/edits_test.go) with Go 1.26.12 and Lean 4.22.0.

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
