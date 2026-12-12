# A — Reuse audit and baseline

**Question.** Can an existing tool supply the extraction or proof interface cheaply enough to change the project?

**Build.** Pin go2lean and leanfran-go revisions. Attempt K1, K3, K4 and K7 unchanged first, then with the minimum documented annotations. Trace one operation from Go source through generated terms to the checked proposition. Inspect license, extension points, external dependencies, semantics for unsupported constructs, and the maintenance cost of carrying patches. Compare Aeneas and Goose on one analogous loop or mutation at the design level.

**Measure.** Per case, distinguish rejected, extracted, executable, bounded search, model theorem and checked correspondence. Record source edits, assumptions, setup time, patch size and one generated example. Verify that the theorem mentions the generated implementation.

**Decision.** Reuse a component if it preserves the required observations and allows independent contracts and reproducible replay. Prefer an adapter when only the interface differs. Recommend replacement only with a concrete semantic or maintenance blocker. Expected learning is which parts already exist and where our contribution would begin.

Read sections 2–4 and 6 of the full plan. Return the common evidence packet in results/A/.
