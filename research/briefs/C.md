# C — Semantics and translation validation

**Question.** How much trust can we remove for straight-line and branching code at reasonable proof cost?

**Build.** Implement just enough Lean syntax and execution rules for K1 and K2, then one K3 back edge. Compare direct proofs over an interpreter with equations plus a simulation lemma. Model unsigned wrap, branch selection, argument passing and division panic. Define how a successful execution relates to its input and output. Inject a reversed branch, wrong width and suppressed panic independently into the simplified representation while holding the deep program fixed.

**Measure.** Separate reusable lemmas from per-function proof lines, kernel replay time, number of residual assumptions and first failing transformation. Replay concrete disagreements. Change both representations in the same way once to demonstrate the blind spot that only an independent oracle catches.

**Decision.** Adopt dual representations if the correspondence proof can be generated from reusable rules and makes D or F easier. If direct interpretation wins, postpone functionalization. If only a shallow model succeeds, label the initial product model-level verification. Deliver the exact statements, proof dependencies and trust diagram.

Read sections 2–4 and 6 of the full plan. Return the common evidence packet in results/C/.
