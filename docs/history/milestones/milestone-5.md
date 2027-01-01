# Milestone 5 — Adopt Vergo in an existing Go module
Historical, not current behavior.

## Outcome

A Go team can discover supported targets, write a property, run it in CI and see when its evidence goes stale. Use the [standalone quota module](../../../testdata/module) to exercise both a single value method and a machine with two events. See the [workflow results](milestone-5-results.md) and [module guide](../../modules.md).

## Intended user journey

These are proposed interfaces. Keep the existing six low-level commands working.

| Step | User action | Required behavior |
|---|---|---|
| 1 | `vergo doctor` | Resolve module root, active workspace, selected toolchains and build context. Give actionable setup guidance. Discovery works without Lean. |
| 2 | `vergo scan ./...` | Inventory package-qualified functions and methods. Report candidate, blocked or load error with a reason, location and next action. Write nothing. |
| 3 | `vergo init` | Create a versioned module manifest explicitly. Refuse accidental overwrite. |
| 4 | `vergo add .:Quota.Take --name take` | Check extraction and rendering, propose paths and create incomplete contract and proof files. A second run preserves edits. |
| 5 | `vergo explain take` | Show the Go declaration, generated Lean signature, domain assumptions, file paths and current obligations. Support this before a contract exists. |
| 6 | `vergo verify take` | Run a fresh check, show the first actionable failure, preserve structured goals, and print an exact rerun command. |
| 7 | `vergo verify --json` | Check all declared targets and platforms. Return one versioned report and a nonzero exit on any unmet requirement. |
| 8 | `vergo status` | Show last evidence, its age and whether inputs still match. Never imply that displaying old evidence reran verification. |

All commands accept `--json`. Reserve stdout for a single JSON document in that mode. Send progress to stderr. Give errors stable codes, source paths relative to the module and suggested commands. Human output should name the failed property and target before displaying Lean internals. Keep descriptions explicitly author-supplied.

### Minimal manifest

Paths resolve from the manifest directory. Defaults select the host unless the user declares platforms. Resolve selectors to canonical Go import paths. Separate the logical target ID from its resolved code identity and bind evidence to both.

```yaml
version: 1
platforms: [linux/amd64, linux/386]
targets:
  - name: take
    package: .
    func: Quota.Take
    contract: verify/Take.lean
    proof: verify/TakeProof.lean
  - name: events
    package: .
    machine: [Quota.Take, Quota.Reset]
    contract: verify/Events.lean
    proof: verify/EventsProof.lean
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
| A. Baseline and interface | Clean example checkout, existing tests and vet recorded, build flags and CI inventoried. Agree on manifest, report schema, exit codes and CLI examples. | First |
| B. Discovery | Package loading and per-symbol probes, reason codes, qualified method identities, timing and memory measurements. Test nested modules, workspaces, tags and a broken package. | A |
| C. Authoring | Doctor, init, add, explain and contract-free signature inspection. Test clean install, shared files, reruns and refusal to overwrite edits. | A, then B for integration |
| D. Execution | Manifest runner over existing check and validate paths, per-platform evidence, status and deterministic JSON. Test failures, missing tools, stale inputs and concurrent edits. | A |
| E. Adoption | Fresh agent uses only released-style CLI and docs in the quota module. Complete both properties, run the drift experiment and collect friction. | B–D |
| F. Independent review | Review contracts against quota behavior, test false-green paths, replay changed sources and rerun Vergo regression gates. Publish a measured pilot report. | E |

After A, B–D can run in parallel against fixed fixtures. Keep shared CLI dispatch and schema integration under one owner. The adoption agent gets the property requirements and a clean checkout. The reviewer freezes the contracts before mutation. Do not give the agent the reference proofs or hidden mutation.

## Release gate

- From a clean checkout, install the CLI and verify one target using only the user guide. Record setup time, first target time, first proof time, commands, retries and manual interventions separately.
- For the example module, report packages discovered, load errors, candidate counts, supported targets and blockers by category. Include cold scan and verification timings. Keep unsupported targets visible and outside the configured verification denominator.
- Verify the method and machine before and after an equivalent edit. Change the capacity boundary and check that both proofs fail. Confirm a deliberately incomplete scaffold fails CI.
- In a standalone fixture, exercise one value method and one multi-method machine. Confirm missing Lean, invalid manifest, duplicate symbols, unsupported targets, partial results and a modified dependency all give actionable outcomes.
- Run existing Vergo verification and historical replay gates. Leave production Go files and module dependencies unchanged. Record any pre-existing failures independently.
- Deliver a quickstart, manifest reference, example CI invocation, evidence sample, limitation list and ranked follow-up backlog.

## Scope boundary

Defer general signed-width support, strings, maps, pointers, floating-point semantics, automated witness search, proof caching, change-based selection, policy enforcement and Quint execution. Use the scan to prioritize those investments. The first candidate for a follow-up is signed widening and range checks in the quota module's IR validator. A separate protocol pilot should exercise real concurrency before adopting Quint broadly.
