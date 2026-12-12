# Milestone 5 — Adopt Vergo in an existing Go module

**Original plan · December 12, 2026** · [Measured results](milestone-5-results.md) · [Module guide](modules.md)

Baseline [Vergo fe3d724](https://github.com/nickethier/vergo/tree/fe3d724) · Pilot [Isopleth 62e2501](https://github.com/nickethier/isopleth/tree/62e2501b9d5b79223fa346eb95a90d092421ea74)

## Outcome

A Go maintainer can find a tractable property, review its precise scope, ask an agent to prove it, and use one command to catch a regression in CI. The adoption path requires no production Go edits, no Vergo source checkout in the consumer, and no new runtime dependencies. A reviewer can tell exactly what passed, what failed, and what remains outside verification.

The release gate has two parts. Use a small public fixture in Vergo for repeatable CI and a separate, private Isopleth checkout for the adoption trial. Keep Isopleth sources and generated evidence out of Vergo. No Isopleth access should be needed to build or test Vergo.

## Pilot and baseline

The planning probe used selected files fetched at the pinned Isopleth revision, including its Go 1.25 module definition. Go 1.26.12 and Lean 4.22.0 ran the checks. The selected packages built and the available strictjson lexer tests passed. A full checkout, repository-wide scan, CI inventory and baseline test run are still required at kickoff.

| Unchanged target | Planning result | Milestone role |
|---|---|---|
| [strictjson.isNumberByte and isNumberTerminator](https://github.com/nickethier/isopleth/blob/62e2501b9d5b79223fa346eb95a90d092421ea74/internal/strictjson/scanner.go#L99-L109) | Translation validated on both Linux widths | First property and second target |
| [evidence.isNumberByte and isNumberTerminator](https://github.com/nickethier/isopleth/blob/62e2501b9d5b79223fa346eb95a90d092421ea74/internal/evidence/json.go#L282-L292) | Translation validated on both Linux widths | Same selectors in another package, shared intent |
| [ir.inRange](https://github.com/nickethier/isopleth/blob/62e2501b9d5b79223fa346eb95a90d092421ea74/internal/ir/validate.go#L173-L175), ir.validExponent | Unsupported int-to-int64 conversion and int64 input respectively | Report exact blocking operation and location |
| ir.IsNameRune, ir.IsName, strictjson.(*scanner).number | Unsupported rune, string and pointer receiver | Explain unsupported signatures without aborting discovery |
| eval.nonneg, eval.Simulate | Unsupported float64 and pointer to ir.Model respectively | Keep the numerical solver explicitly outside the claim |

Translation validation checks agreement with quoted IR. The four user properties remain to be proved. No conclusion about full JSON validity, dimensional correctness, resource conservation or prediction accuracy follows from these classifiers.

### Two properties, four implementations, eight checks

1. For each byte, number-character membership is exactly ASCII digits, plus, minus, period, uppercase E or lowercase e. This describes a token alphabet. A lone plus sign still belongs to that alphabet.
2. For each byte, delimiter membership is exactly space, tab, LF, CR, comma, right brace or right bracket. EOF belongs to the caller's control flow.

Share one contract file per property across both packages. Express the allowed sets independently of the implementation's branch order. For the current Nat representation, quantify over 0 through 255. Compile each target in its own Lean project. Keep proofs independently replaceable, even if initially identical. Separately compare all 256 values per function against a table oracle in temporary same-package tests. The shared contract establishes consistency on the byte domain without requiring a cross-package equivalence engine.

**Decisive experiment.** Remove uppercase E from only the evidence classifier in a disposable checkout. Input 69 distinguishes it. The original proof must no longer pass for that target on either width. The other six checks should remain green. Report the concrete mismatch from the independent oracle separately from Lean's failure to close a goal. Restore the source and repeat with a semantics-preserving rewrite that requires no contract change.

## Intended user journey

These are proposed interfaces. Keep the existing six low-level commands working.

| Step | User action | Required behavior |
|---|---|---|
| 1 | `vergo doctor` | Resolve module root, active workspace, selected toolchains and build context. Give actionable setup guidance. Discovery works without Lean. |
| 2 | `vergo scan ./...` | Inventory package-qualified functions and methods. Report candidate, blocked or load error with a reason, location and next action. Write nothing. |
| 3 | `vergo init` | Create a versioned module manifest explicitly. Refuse accidental overwrite. |
| 4 | `vergo add ./internal/strictjson:isNumberByte --name strict-number` | Check extraction and rendering, propose paths and create incomplete contract and proof files. A second run preserves edits. |
| 5 | `vergo explain strict-number` | Show the Go declaration, generated Lean signature, domain assumptions, file paths and current obligations. Support this before a contract exists. |
| 6 | `vergo verify strict-number` | Run a fresh check, show the first actionable failure, preserve structured goals, and print an exact rerun command. |
| 7 | `vergo verify --json` | Check all declared targets and platforms. Return one versioned report and a nonzero exit on any unmet requirement. |
| 8 | `vergo status` | Show last evidence, its age and whether inputs still match. Never imply that displaying old evidence reran verification. |

All commands accept `--json`. Reserve stdout for a single JSON document in that mode. Send progress to stderr. Give errors stable codes, source paths relative to the module and suggested commands. Human output should name the failed property and target before displaying Lean internals. Keep descriptions explicitly author-supplied.

### Minimal manifest

Paths resolve from the manifest directory. Defaults select the host unless the user declares platforms. Resolve selectors to canonical Go import paths. Separate the logical target ID from its resolved code identity and bind evidence to both.

```yaml
version: 1
platforms: [linux/amd64, linux/386]
targets:
  - name: strict-number
    engine: lean
    package: ./internal/strictjson
    func: isNumberByte
    contract: verify/json/NumberByte.lean
    proof: internal/strictjson/verify/NumberByteProof.lean
  - name: evidence-number
    engine: lean
    package: ./internal/evidence
    func: isNumberByte
    contract: verify/json/NumberByte.lean
    proof: internal/evidence/verify/NumberByteProof.lean
```

Use exactly one of `func` and `machine`. Support existing built-in specifications and helper proofs through explicit advanced options. Reject duplicate IDs, conflicting selector choices, unknown fields, missing files and unimplemented engines. Never silently skip a target. Keep engine-specific fields separate so the [Quint proposal](https://github.com/nickethier/vergo/blob/2c31361/research/quint/ux-proposal.md) can extend the format later.

### Verification semantics

- Scan distinguishes a signature match from successful extraction and rendering. Run cheap package discovery first and reuse package loads for detailed probes. One unsupported function must not discard its siblings. Report the first known blocker without claiming complete diagnosis.
- Generated scaffolds start incomplete. Do not generate a passing placeholder. Report `model_proved` only for the specific proposition checked. Show its contract path and digest. Reviewing the proposition remains a human responsibility.
- Keep eligibility, translation, property proof and evidence freshness separate. Distinguish a proof error, timeout, missing tool, unsupported feature, stale result and confirmed counterexample. Preserve current engine statuses in the report.
- Reuse build fingerprints and pre/post input checks. Include the resolved target, build context, verifier version, toolchain, contracts, helper proofs, assumptions and artifact digests. Expand the whole matrix before execution. Count required and completed checks separately. Empty selection, missing results and failed checks cannot produce success.
- Store local receipts outside the source package inputs. Recompute relevant fingerprints for status. On uncertainty report unknown freshness. Run fresh verification for CI in this milestone. Never execute untrusted Lean code during discovery. Run proof jobs without secrets in an isolated environment.

## Implementation sequence and ownership

| Workstream | Deliverable and gate | Dependency |
|---|---|---|
| A. Baseline and interface | Clean Isopleth checkout, existing tests and vet recorded, build flags and CI inventoried. Agree on manifest, report schema, exit codes and CLI examples. | First |
| B. Discovery | Package loading and per-symbol probes, reason codes, qualified method identities, timing and memory measurements. Test nested modules, workspaces, tags and a broken package. | A |
| C. Authoring | Doctor, init, add, explain and contract-free signature inspection. Test clean install, shared files, reruns and refusal to overwrite edits. | A, then B for integration |
| D. Execution | Manifest runner over existing check and validate paths, per-platform evidence, status and deterministic JSON. Test failures, missing tools, stale inputs and concurrent edits. | A |
| E. Adoption | Fresh agent uses only released-style CLI and docs in Isopleth. Complete both properties, run the drift experiment and collect friction. | B–D |
| F. Independent review | Review contracts against intended byte sets, test false-green paths, replay changed sources and rerun Vergo regression gates. Publish a measured pilot report. | E |

After A, B–D can run in parallel against fixed fixtures. Keep shared CLI dispatch and schema integration under one owner. The adoption agent gets the property requirements and a clean checkout. The reviewer freezes the contracts before mutation. Do not give the agent the reference proofs or hidden mutation.

## Release gate

- From a clean checkout, install the CLI and verify one target using only the user guide. Record setup time, first target time, first proof time, commands, retries and manual interventions separately.
- On Isopleth, report packages discovered, load errors, candidate counts, supported targets and blockers by category. Include cold scan and verification timings. Keep unsupported targets visible and outside the configured verification denominator.
- Complete eight independent property checks. Pass the full byte oracle and the one-package regression experiment. Detect a changed shared contract as stale for both consumers. Confirm a deliberately incomplete scaffold fails CI.
- In a standalone fixture, exercise one value method and one multi-method machine. Confirm missing Lean, invalid manifest, duplicate symbols, unsupported targets, partial results and a modified dependency all give actionable outcomes.
- Run existing Vergo verification and historical replay gates. In Isopleth run the repository-prescribed Go tests, vet and CLI build. Leave production Go files and module dependencies unchanged. Record any pre-existing failures independently.
- Deliver a quickstart, manifest reference, example CI invocation, evidence sample, limitation list and ranked follow-up backlog. Keep the Isopleth adoption changes separately reviewable.

## Scope boundary

Defer general signed-width support, strings, maps, pointers, floating-point semantics, automated witness search, proof caching, change-based selection, policy enforcement and Quint execution. Use the scan to prioritize those investments. The first candidate for a follow-up is signed widening and range checks in Isopleth's IR validator. A separate protocol pilot should exercise real concurrency before adopting Quint broadly.
