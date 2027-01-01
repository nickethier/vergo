# F — What proof work remains after deterministic tactics?
Historical, not current behavior.

**Decision.** Start with a deterministic tactic pass plus a mechanism for submitting checked auxiliary proofs. Keep proof search orchestration experimental. The fixed grammar closed two of four model goals, including the exact transfer contract. Two loop goals needed structure the fixed grammar cannot express. We have no comparison between agent workflows yet.

## Scope and reproduction

Run `python3 replay.py` from this directory with Python 3.10+ and the Linux x86_64 Lean 4.22.0 release on PATH. Use a fresh checkout. The script verifies the exact version and digests in freeze.json, rebuilds each declaration in a fresh temporary directory using Std, then replaces checks.log and results.csv. It tolerates failed K3/K4 baseline attempts by design. Every successful proof and defect witness must replay. The Go fixture hash identifies the reference input. Models.lean is **handwritten**. No extraction or Go correspondence was established here.

Prediction for the pilot was that local arithmetic would respond to simplification and omega while loops would need induction. The initial K1 script listed unused definitions in simp, which warnings-as-errors rejected. Its final recipe selects only the current function. The reported baseline is a tuned engineering baseline, with no blinded trial.

| Goal | Fixed recipe | Additional evidence |
|---|---|---|
| K1 bounded natural capacity | Proved | Same recipe proved the branch rewrite. An independently checked witness refutes wrapping addition at (100,90,2^64−1). |
| K3 modular sum | Open | K3.proof proves a relation modulo 512 between twice the accumulator and a quadratic expression, then recovers the quotient modulo 256. |
| K4 lower bound | Open | K4.proof inducts on fuel with lower and upper partition invariants. It establishes a successful return within length+1 steps and the full split for sorted inputs. |
| K8 exact transfer | Proved | Returning unchanged state and false at (3,4,2) preserves total but violates the contract. Lean checked this discrepancy. |

The two additional proof files are post-hoc examples by the track author, checked against the same goals. They are trusted input files outside the restricted proposal format. Their success demonstrates feasibility, with no inference about agent success rates. In K4, natural arithmetic and list indexing abstract machine integers. The model merges invalid reads and exhausted fuel into none. Requiring some rules out both on the proven domain. Heap behavior, machine-width midpoint safety and source correspondence require independent arguments.

## Evidence and acceptance controls

results.csv records one replay per treatment, with full Lean process times including startup. See checks.log for exact goal statements, accepted axioms and failed diagnostics. Failed attempts can print sorryAx during error recovery and always retain a nonzero compiler status. Their suggested constraints are not defect witnesses.

Five packet controls reject an extra impossible antecedent, a substituted implementation, a placeholder, a direct axiom and a request to edit unrelated files. A changed model checksum fails validation. A final trusted test injects a forged axiom via a helper theorem. Lean accepts the declaration and the dependency check rejects it, as required. Approved dependencies are propext, Classical.choice and Quot.sound.

The validator accepts exact statement text and short lists of named tactics. The caller fixes the implementation slot. The checker, freeze manifest, imports, toolchain and post-hoc proof files must come from trusted revisions. Hash checks do not isolate arbitrary agent-written Lean or prevent replacing the checker itself. Never give a proposal control of the harness. The contract lock prevents weakening a reviewed goal, but cannot detect vacuity already present in the original statement.

## Remaining experiment

Zero of the 24 independent agent trials ran. No agent cost, timing distribution, repair comparison or transcripts are available. The current single research session and authored proof files are excluded. Before running the comparison, provide both arms an identical isolated proof editor that permits local lemmas and induction. The baseline grammar cannot express either loop proof. Freeze the models and propositions, hide example solutions and logs, and randomly assign fresh sessions under the plan's 20-check and 15-minute caps.

Common prompt for both arms

> Prove the supplied target by changing only its proof body. Preserve all assumptions and models. Submit a replayable proof or the smallest unresolved subgoal. If you suspect a defect, provide concrete inputs and observations.

The raw arm receives the Lean output. The structured arm additionally receives goal names and a fixed catalog of lemma signatures. Compare solved tasks, repairs after an equivalent edit, budget and replay time. Reverse the recommendation on orchestration if the structured arm shows a reproducible advantage under matched budgets. A stronger deterministic induction tactic is a competing explanation to test before scaling.
