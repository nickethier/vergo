# Vergo roadmap

This page lists current work, next steps and longer-term goals. Completed milestones are in the [history index](history/README.md).

The goal is unchanged. An agent should be able to take a Go function and a reviewed contract, identify the remaining proof obligations, supply Lean proofs and replay them after a source change. For distributed code, an agent should be able to check a Go service against a Quint model under fault schedules and keep every counterexample as a regression.

## Current work

### Logical IR and proof engines

The [proposed design](design/logical-verification.md) makes a validated plan the common input to proof engines. Production Lean verification remains authoritative. The design is not the production path. L3 [#417](https://github.com/nickethier/vergo/pull/417) and L5 [#416](https://github.com/nickethier/vergo/pull/416) share the single-obligation dispatch contract.

| Stage | Deliverable | Requires |
| --- | --- | --- |
| [L0 #399](https://github.com/nickethier/vergo/issues/399) | Define the verification architecture and trust model | PR #398 |
| [L1 #400](https://github.com/nickethier/vergo/issues/400) | Build a validated, canonical logical IR | L0 |
| [L2 #401](https://github.com/nickethier/vergo/issues/401) | [Generate scalar plans and caller obligations](design/logical-verification.md#l2-generation) from current Go rules | L1 |
| [L3 #402](https://github.com/nickethier/vergo/issues/402) | [Audit scalar obligations with fresh and persistent Lean](design/logical-verification.md#l3-implementation-and-comparison) | L2 |
| [L4 #403](https://github.com/nickethier/vergo/issues/403) | [Check v1 native certificates](design/logical-verification.md#native-certificates) with a bounded Go kernel | L1 |
| [L5 #404](https://github.com/nickethier/vergo/issues/404) | [Search for scalar certificates and witnesses](../internal/native) in Go | L2, L4 |
| [L6 #405](https://github.com/nickethier/vergo/issues/405) | [Replay exact native certificates in Lean](design/logical-verification.md#replaying-a-certificate) | L3, L5 |
| [L7 #406](https://github.com/nickethier/vergo/issues/406) | [Recheck cached scalar proof artifacts against current source](design/logical-verification.md#incremental-scalar-verification) | L6 |
| [L8 #407](https://github.com/nickethier/vergo/issues/407) | [Check loop and storage models for four service rules](design/logical-verification.md#l8-service-rules) | L7 |

L6 added certificate replay. L7 rechecks cached scalar artifacts. The L8 experiment pairs reviewed Lean models with compiled Go observations. General loop and storage lowering remains open.

### Native Go proofs

Use the [coverage inventory](design/logical-verification.md#n0-native-coverage-inventory) to measure changes against the full shop corpus and scalar controls. [N1 word semantics](design/logical-verification.md#n1-word-semantics) cover integer widths and acyclic Boolean branches. Share obligation identities and caller dependencies with [modular contracts #422](https://github.com/nickethier/vergo/issues/422). Production verification stays on Lean. Use the opt-in scalar command for N7 evaluation.

| Stage | Deliverable | Requires |
| --- | --- | --- |
| [N0 #443](https://github.com/nickethier/vergo/issues/443) | Inventory native lowering, proof coverage and cost | L8 |
| [N1 #444](https://github.com/nickethier/vergo/issues/444) | Expand integer and Boolean logical IR | N0 |
| [N2 #445](https://github.com/nickethier/vergo/issues/445) | [Add checked equational reasoning to native proofs](design/logical-verification.md#n2-equational-reasoning) | N0 |
| [N3 #446](https://github.com/nickethier/vergo/issues/446) | [Check branch and guard derivations](design/logical-verification.md#n3-branch-proofs) | N1, N2 |
| [N4 #447](https://github.com/nickethier/vergo/issues/447) | [Decide finite scalar goals with checked bit-vector proofs](design/logical-verification.md#n4-bounded-bit-vector-proofs) | N2 |
| [N5 #448](https://github.com/nickethier/vergo/issues/448) | Lower structured values and storage with explicit frames | N1 |
| [N6 #449](https://github.com/nickethier/vergo/issues/449) | [Generate and check inductive loop obligations](design/logical-verification.md#n6-read-only-range-induction) | N5 |
| [N7 #450](https://github.com/nickethier/vergo/issues/450) | [Integrate native verification policies and receipts](design/logical-verification.md#scalar-rollout-boundary) | N3, N4, N6 |
| [N8 #451](https://github.com/nickethier/vergo/issues/451) | [Reuse source analysis and recheck affected dependencies](design/logical-verification.md#n8-analysis-sessions) | N7 |

[N5 storage coverage and gaps](design/logical-verification.md#n5-structured-storage) include the shop state and account controls.

### Modular contracts

[Implementation tracker #422](https://github.com/nickethier/vergo/issues/422) consolidates [discussion #384](https://github.com/nickethier/vergo/discussions/384). The proposed pilot checks one function’s guarantees and every reached direct call in the selected build. A caller needs no authored rule. Keep rules for independent properties and Quint models for event sequences.

In test files, `ContractF` defaults to the package function `F`. A leading `c.For(target)` selects a function explicitly regardless of suffix, including imported functions and method expressions. Binding a target does not grant a proof. Support equivalent inline clauses behind a constant-false guard. Unguarded closures changed caller inlining in the [compiler experiment](https://github.com/nickethier/vergo/discussions/384#discussioncomment-20965484). Recheck the exact marker API against both functions and callers.

| Stage | Deliverable | Requires |
|---|---|---|
| [MC0 #423](https://github.com/nickethier/vergo/issues/423) | [Contract semantics, scope and shared fixtures](modular-contracts.md) | L0–L2 |
| [MC1 #424](https://github.com/nickethier/vergo/issues/424) | [Bind external declarations](modular-contracts.md#which-function-owns-a-contract) to production functions | MC0 |
| [MC2 #425](https://github.com/nickethier/vergo/issues/425) | Support [guarded inline declarations](modular-contracts.md#inline-declarations) and measure compiler impact | MC1 |
| [MC3 #426](https://github.com/nickethier/vergo/issues/426) | [Inventory direct callers](modular-contracts.md#caller-coverage) and preserve call-site coverage | MC0 |
| [MC4 #427](https://github.com/nickethier/vergo/issues/427) | [Generate scalar implementation roots](modular-contracts.md#implementation-checks) and check predicate safety | MC1 |
| [MC5 #428](https://github.com/nickethier/vergo/issues/428) | [Check ordinary caller roots and replay violations](modular-contracts.md#caller-checks-and-replay) | MC3, MC4 |
| [MC6 #429](https://github.com/nickethier/vergo/issues/429) | [Reuse checked postconditions](modular-contracts.md#checked-summaries) across call boundaries | MC5 |
| [MC7 #430](https://github.com/nickethier/vergo/issues/430) | Expose [coverage and diagnostics](modular-contracts.md#using-the-pilot) and check the scalar pilot in CI | MC2, MC6 |
| [MC8 #431](https://github.com/nickethier/vergo/issues/431) | [Bind incremental evidence and review production readiness](modular-contracts.md#incremental-evidence-and-production-review) | MC7, L7 |
| [MC9a #432](https://github.com/nickethier/vergo/issues/432) | Generate [implicit Go safety obligations](modular-contracts.md#operation-safety) at execution sites | MC5, L8 for storage |
| [MC9b #433](https://github.com/nickethier/vergo/issues/433) | Bind [reviewed loop and storage models](modular-contracts.md#loop-and-storage-models) to L8, N5 and N6 | MC6, MC9a, L8 |
| [MC10 #434](https://github.com/nickethier/vergo/issues/434) | [Suggest sufficient preconditions](modular-contracts.md#advisory-preconditions) without changing verification | MC9a |

Extend L2’s path-sensitive checks from reviewed predicates in selected rules to production function roots. Preserve every site even when claims share an ID. A caller may use a checked guarantee only after proving its preconditions at that site. Require audited Lean evidence across the complete pilot plan. L6 is needed for exact native replay. Keep experimental results outside production receipts and inferred conditions out of assumptions.

MC7 targets pure, acyclic scalar functions. Both forms must prove the guarded quota caller and reproduce the invalid wrapper call. Report unresolved callers separately. Review production adoption in MC8.

### Proof performance experiments

The [shared corpus and measurements](../internal/proofbench/README.md) cover the production baseline, a persistent Lean process, direct expressions and a typed Go representation. CI runs the scalar corpus through one persistent worker and fresh controls. Production proofs and audits still use fresh processes.

### Verification receipts

[Receipt freshness](https://github.com/nickethier/vergo/issues/389) compares the current package and inputs with the recorded ones for Lean, Quint and Go conformance. Each engine still validates its own evidence. Checks run serially with a separate target environment for each platform. Experimental certificates remain outside production receipts.

### Rule assumptions

[Rule contracts](https://github.com/nickethier/vergo/issues/387) record which input length bounds and time ordering premises each proof attempt uses. Only the successful attempt supplies the assumptions and time warning in a report.

### Reliability and consolidation

The [evaluation tracker](https://github.com/nickethier/vergo/issues/382) records the completed consolidation and scan changes. Next, measure cold setup and warm verification [#371](https://github.com/nickethier/vergo/issues/371) alongside the retry workloads [#379](https://github.com/nickethier/vergo/issues/379). Establish a baseline before changing proof search or budgets.

The reader [#372](https://github.com/nickethier/vergo/issues/372) and interface [#373](https://github.com/nickethier/vergo/issues/373) changes share the [call and measurement contracts](testing-and-ci.md#comparing-verification-changes). Review native and modular proof coverage independently on the same base revision. Experimental results remain separate from production receipts.

### Standard-library coverage

Proved library functions are listed in [stdlib/README.md](../stdlib/README.md).

| Issue | Goal | State |
| --- | --- | --- |
| [#88](https://github.com/nickethier/vergo/issues/88) | Assembly and ABI evidence for `strings.Compare` | Open. Vergo currently assumes the documented result of `strings.Compare` and reports that assumption by name. The assembly path itself is not proved. |
| [#89](https://github.com/nickethier/vergo/issues/89) | Interface conversion and `runtime.mapclone` for `maps.Clone` | Open. |

### Real module coverage

[Real module coverage](module-coverage.md) scans a pinned set of popular Go modules. CI refreshes it on main after each merge.

### Go rules about structs

[Rule coverage](rule-coverage.md) proves a fixed set of ordinary Go rules. CI refreshes it on main after each merge. Next are methods on named slices. Two loops in one rule stay deferred: the only benchmark rule that needs them, `RuleTotalNonNegative`, is false for huge slices.

### Distributed services and Quint

[Test a Go service against a Quint model](quint-testing.md) is the user guide. The [reference](quint-reference.md) has the details. [Code that sends messages](quint-messages.md) covers networks, clocks and crashes.

### Native conformance

[Native conformance](native-conformance.md) compares compiled Go with the generated Lean model through `vergo conform`.

## Next steps

- Review source lowering and versioned obligations for loops and storage before extending the scalar engines. Keep production receipts unchanged pending a separate rollout review.
- Close the assembly and runtime gaps tracked in #88 and #89, or keep the named assumptions explicit.
- Extend rule coverage to methods on named slices.

## Longer-term work

Plan concurrency and the Go memory model, complex numbers, unsafe memory and layout, reflection, package initialization and external effects separately. The Quint track tests concurrent and distributed behavior against models but does not prove it.
