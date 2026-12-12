# B — Choose the Go extraction boundary

**Question.** Which frontend retains enough high-level structure while making evaluation order explicit?

**Build.** Compare typed AST via go/packages and go/types with x/tools/go/ssa for K1–K8. Emit normalized dumps for K1, K3 and K4. For K1 and K7 inspect compiler IR or SSA diagnostics on the pinned toolchain and identify what a native hook would recover. A dump is a comparison artifact, never a production parser. Include a short-circuit division guard and a parallel assignment swapping two loop variables.

**Measure.** Count implicit checks requiring reconstruction, lost source spans, control-flow nodes, synthetic operations, unsupported instructions and unstable IDs across repeat builds. Trace int width on amd64 and 386 via target type sizes. Show whether edge arguments preserve simultaneous phi updates.

**Decision.** Prefer public SSA when it captures execution order and typed AST metadata fills the gaps. Keep structured AST lowering if reconstructing simple loops materially increases proof burden in D. Require a specific irrecoverable semantic gap before approving a compiler fork. Deliver a minimal serialized function and a rejected-feature diagnostic.

Read sections 2–4 and 6 of the full plan. Return the common evidence packet in results/B/.
