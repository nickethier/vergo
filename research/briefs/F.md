# F — Agent proof economics and specification quality

**Question.** Does the agent add measurable value beyond fixed tactics, and do proofs survive code changes?

**Build.** Use frozen K1, K3, K4 and K8 propositions. Compare a fixed tactic script, an agent with raw Lean diagnostics, and the same agent with named subgoals and a shared lemma catalog. Use identical models and theorem statements across treatments. Start fresh sessions with three trials per agent arm per task, capped at 15 minutes and 20 Lean checks per trial. Report actual token use and any human hints. These are pilot budgets, not performance targets.

**Controls.** Challenge an always-rejecting migration, an impossible precondition and a theorem about an unused model. Test a harmless Fits rewrite and a behavior change. Reject altered proposition types, unapproved axioms, placeholders and edits outside proof files. Rebuild from a clean trusted project with a fixed import set. Inspect transitive axioms and verify the target declaration against the frozen type.

**Measure.** Per task report solved trials, median and range of time, model cost, proof replay time, repairs after edits and concrete defects found. A failed tactic is not a counterexample. Count a mutant as detected only with a witness or checked refutation. Keep inconclusive trials visible.

**Decision.** Build agent coordination only if decomposition improves completion or repair cost over raw diagnostics on the same tasks. Prefer deterministic tactics for routine arithmetic. Small samples guide the next experiment and cannot establish broad reliability. Deliver prompts, transcripts, patches and standalone replay commands.

Read sections 2–4 and 6 of the full plan. Return the common evidence packet in results/F/.
