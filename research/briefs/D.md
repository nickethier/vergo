# D — Loop reconstruction versus direct invariants

**Question.** Do structured recursive functions reduce effort relative to proving a control-flow invariant directly?

**Build.** Give both approaches the same K3 and K4 contracts. For recursion, derive state parameters from edge arguments and a decreasing measure. For direct proofs, attach invariants to the loop header and prove initiation, preservation, exit and progress. For K4 try the interval [lo,hi), prefix/suffix partition, and measure hi−lo. Derive midpoint safety under target-width arithmetic. Run both mutants.

**Measure.** Record proof obligations by kind, arithmetic bridge lemmas, required hints, manual edits, elapsed time, and replay cost. Re-run after renaming locals and rewriting a loop without changing behavior. State precisely how termination was established.

**Decision.** Select the simpler interface that proves total K4 and survives refactors. If neither closes K4, report the first unresolved goal and isolate whether it is a missing word lemma, inadequate invariant, extraction defect or search failure. Keep K3 as the initial loop milestone.

Read sections 2–4 and 6 of the full plan. Return the common evidence packet in results/D/.
