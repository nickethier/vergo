# Vergo • Feasibility results and implementation plan
Historical, not current behavior.

> The [Milestone 3 follow-up](m3/README.md) ran the 24 proof sessions proposed here on extracted Go models.

**Decision — build a narrow verifier around public Go SSA, typed source information and direct Lean execution rules.** The first useful product milestone is a repeatable check of a reviewed contract over a Go function after a code change. Keep the frontend replaceable. The experiments do not justify maintaining a Go compiler fork, generating a second functional model for every function, or building a distributed proof service yet.

## What actually worked

The end-to-end prototype reads a Go package, builds public SSA, serializes typed operations and edge arguments, and translates the acyclic capacity predicate into the input language of a small Lean interpreter. Lean checked that both a short-circuit expression and an equivalent early return accept exactly when the **mathematical** sum of two unsigned 64-bit operands fits within capacity.

For the wrapping implementation, used = 90 and requested = 2^64−1 yield machine sum 89. Capacity 100 therefore passes. Lean checked that this input violates the contract. Native Go reproduced it. This is the regression to keep as the verifier grows.

**Trust boundary.** The kernel checks a theorem about the generated model. The extractor, adapter, semantic definitions, package selection and specification remain trusted. The translation is specialized to the fixture. Lean has not certified the Go compiler, executable, or a general transformation from SSA. A model that simplifies the same operation incorrectly in two places can pass an equivalence check. Keep an independent oracle.

## Experiment ledger

| Track | Observation | Decision and condition for revisiting |
|---|---|---|
| [A · Existing tools](results/A/report.md) | leanfran-go generated the scalar obligation and Lean accepted the proof. go2lean emitted all ten functions, but its default proof domain omits spare-capacity input slices and permits fuel exhaustion. | Use both as baselines. Adopt a backend when it expresses our total correctness and alias contracts without narrowing the domain. |
| [B · Extraction](results/B/report.md) | 3,536 differential cases passed across five functions. Swapping values sequentially instead of simultaneously at a loop edge corrupted the result. 24 of 89 fixture instructions lacked a token position. | Use SSA with typed AST source mapping and simultaneous edge arguments. Revisit compiler hooks only for demonstrated semantic gaps. |
| [C · Semantics](results/C/report.md) | Direct K1 proof took four theorem lines versus sixteen with simulation. A correlated bug survived agreement but failed an independent observation. | Prove directly on the interpreter first. Add an abstraction when it saves proof work across multiple functions. |
| [D · Loops](results/D/report.md) | Both styles proved termination and partition properties for handwritten binary search. K4 proof bodies were 15 versus 16 lines. | Start with header invariants. No clear timing winner from one trial. Re-evaluate on generated loops. |
| [E · Mutation](results/E/report.md) | All 3,699 slice cases and 90 pointer cases matched the small heap model. In 358 of 603 cases with disjoint logical ranges and a nonempty reader, ignoring append was unsound. | Reject alias-sensitive mutation. A future freshness rule needs a checked justification. These counts are from enumeration, not workload frequencies. |
| [F · Proof work](results/F/report.md) | Fixed tactics closed 2 of 4 model contracts. Additional induction proofs closed the loop goals. Seven rejection controls passed. | Ship deterministic tactics and checked proof files first. No agent performance claim until controlled trials. |
| [G · Integration](results/G/report.md) | K1 passed through SSA. Separate AST tests accepted benign edits and rejected four changes. K3 and K8 used recognized templates, and the migration sequence was defined in Lean. | Keep the K1 path. Replace templates before counting any other case as general extraction. |

The coordinator replayed preflight and A–G from a clean Git export. All eight commands exited successfully, including expected failures within the suites. Go 1.26.12, linux/amd64 and Lean 4.22.0 were used, with a separate Lean 4.35.0 for A. Source fixtures were shared. Lean models and goals varied across tracks, so line counts and timings are within-track observations only.

## Proposed implementation sequence

1. **Package and evidence boundary.** Generalize B into a Go package loader and a versioned typed representation with stable value IDs. Record target, build tags, reachable source and dependency digests, extractor and semantics versions, contract and toolchain. Emit unsupported diagnostics with source spans. Pass the swap and short-circuit cases, reject receive and unknown operations. Make regeneration mandatory until dependency invalidation is tested.
2. **Scalar verifier.** Replace G's fixture-specific adapter with validated branch, edge, arithmetic and return rules. Handle K1 and K2, including panic on zero divisor. Bind the checked declaration to an approved contract and implementation identity. Reproduce the overflow witness and reject a dropped panic. Expose one check command with separate outcomes for proved model, unsupported, witness, and unknown.
3. **Generated loops.** Replace Sum8 recognition with block transitions from SSA. Prove progress and accumulator preservation, run all 256 inputs, then port LowerBound. Require bounds, termination and partition for sorted inputs. Reject the progress mutant and reproduce the duplicate-key error. Keep read-only slice contents stable and explicitly model target int bounds.
4. **Compositional decisions.** Lower structs, multiple returns and guarded transfers for Move. Retain exact acceptance and rejection as well as total conservation. Translate a Go sequence driver before claiming composition over actual Go calls. Reject both the always-reject and destination-overflow mutants.
5. **Proof assistance experiment.** Run the pending 24 independent trials on frozen extracted models in fresh isolated sessions. Compare raw diagnostics with named subgoals and a lemma catalog. Use identical budgets and record retries, cost, checks and repair effort. Separate proof authors from contract maintainers. No trial may see the reference proofs. Advance orchestration only if it improves completion or repair cost.
6. **Optional mutation milestone.** Prove a local buffer cannot escape before functionalizing Twice. Reject unknown helper effects. Preserve Touch and AppendRead as blockers for broader support. Reopen general heap work only for a concrete package that requires it.

**Immediate engineering task.** Implement a generic acyclic SSA checker and test it against an unseen capacity predicate with renamed parameters, nested branches and an independent contract. A passing result must survive a harmless rewrite and fail on a seeded arithmetic error. This distinguishes a reusable verifier from the successful fixture demonstration.
