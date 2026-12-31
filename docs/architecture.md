# Verification architecture

Vergo checks claims about a model extracted from Go. The **current path** loads typed Go, builds SSA and lowers the selected program in [core](../internal/core). The [rule workflow](rules.md) can find a concrete failure in Go before proving anything. For proofs, Vergo renders the model and contract in Lean, checks the expected theorem and audits its axioms. The [obligations packet](obligations.md) identifies sites for authors. A site can require several logical claims, and some sites only provide context.

## L0 decision

Make a complete plan of logical obligations the interface between Go semantics and proof engines. Keep the semantic program as the authority for execution, effects and target-specific behavior. Generate proofs separately from checking them. This design governs the [L0–L8 track](roadmap.md#logical-ir-and-proof-engines). The production CLI, receipts, authored proofs, native conformance and Quint workflows remain unchanged.

```mermaid
flowchart TD
    A[Go semantic program] --> B[Condition generator]
    C[Reviewed contracts] --> B
    B --> D[Validated plan]
    D --> E[Planner]
    E --> F[Go proof search]
    E --> G[Lean proof search]
    F --> H[Native checker]
    F -->|Certificate replay| I[Lean checker and audit]
    G --> I
    D --> H
    D --> I
    H --> J[Evidence policy]
    I --> J
    D --> J
```

The planner can change engines or restart Lean without changing the claim. The checkers get the expected obligation from the plan independently of proof search. Every check covers a model proposition. Connecting that proposition to the Go program still depends on extraction, lowering, the reviewed specification and completeness of condition generation.

| Boundary | Design and ownership |
|---|---|
| Semantic program to plan | [Logical IR](logical-ir.md) defines sorts, canonical bytes and condition generation. Keep Go-specific decisions in the frontend. A backend must never infer a missing assumption. |
| Plan to attempts | [Shared contracts](logical-contracts.md) separate claim identity, source provenance, execution budget and required evidence. Engines receive the validated mathematical problem without SSA or a Lean template. |
| Candidate to check | [Native certificates](native-certificates.md) give a small Go checker a derivation it can reconstruct. Lean can prove the same goal separately or replay the derivation. |
| Checks to decision | [Engine and evidence policy](verification-engines.md) covers process lifetime, retries, audit and cache reuse. Only a complete plan can satisfy the requested evidence policy. |

Keep the logical value types independent of core, engines and the CLI. The condition generator imports core and logic. Native search and checking import the certificate format separately. The checker must build and run without importing search, Lean or any external solver. Compose engines at the application boundary. Defer a public wire protocol until two implementations exercise these internal contracts.

## First rollout

1. Run the new generator alongside the existing path on the [pinned cases](../internal/proofbench/corpus.json). Compare logical evaluation to Go and outcomes to production. Report unsupported cases and mismatches individually. Keep the benchmark worker outside the trusted path.
2. After L1, develop L2 and L4 in parallel. A hand-built inverse proof can test the checker before automated generation exists. L3 can proceed alongside L5 after their prerequisites land.
3. Keep the legacy path authoritative throughout comparison. For an unsupported fragment route the original complete rule through its existing workflow where permitted. A mismatch blocks promotion for the affected fragment. Preserve both artifacts for diagnosis. Never turn an incomplete translation into a smaller successful plan.
4. Require a separate rollout review before enabling a fragment. Check outcome parity, negative controls, failure recovery, policy and evidence compatibility. Measure full workflow and isolated costs separately using the [pilot protocol](../internal/proofbench/README.md). Report coverage, elapsed time, allocations, certificate bytes and trusted dependencies. Disable the new route to roll back without changing legacy receipts.

## Acceptance examples

| Input or change | Required behavior |
|---|---|
| RuleGuarded and RuleOverflow on (1, 255) | Preserve the guard. Confirm overflow against Go. The initial equality calculus can leave the guarded proof unresolved. |
| RuleInverse with a valid native certificate and an unrelated proof of the same goal in Lean | Both checks can satisfy policy both. Policy replay still needs translation of the exact certificate. |
| A caller on two paths with one missing precondition proof | Reject the incomplete plan even if the callee is verified. |
| A warm request that depends on a previous declaration | Reject the contaminated result and retire the worker. |
| A changed target width or dependency | Rebuild affected identities and require current checks. |
| A loop or mutating receiver before L8 | Return unsupported from scalar lowering and preserve original coverage. |

L8 starts with the shop examples for account mutation and slice traversal. Require explicit state versions and a frame describing unchanged storage. Separate nil, bounds, capacity and backing storage identity. For loops require initialization, preservation and exit, plus progress where termination is claimed. Keep unmodeled aliasing or effects unsupported until differential tests cover those cases.
