# G — Integration and maintenance trial

**Question.** Does the chosen path still work when an actual Go edit invalidates a proof?

**Build.** Integrate K1, the strongest supported loop and K8 using the selected frontend and proof interface. Prove that folding Move over any finite sequence of requests preserves the initial mathematical total, using the single-step theorem for both acceptance and rejection. Include exact transfer in the single-step theorem. Record the Go-to-model link for the fold separately if the fold exists only in Lean.

**Replay.** From a clean checkout regenerate, check and fingerprint the evidence. Apply a comment edit, a semantics-preserving rewrite, a dependency behavior change, the overflow mutant, and a contract edit separately. Verify that stale artifacts cannot be reported as current. Independently reproduce a witness in native Go. Ask another reviewer to rerun the package without the author's local cache.

**Decision.** Ship a narrow pilot only for the cases whose full declared assurance level replays. If K8 is blocked, choose K1 plus K3 as the first implementation target and capture the missing capability. If even K1 cannot be tied to the source and replayed, stop runtime work and fix that boundary first.

Read sections 2–4 and 6 of the full plan. Return the common evidence packet in results/G/.
