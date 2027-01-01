# Milestone 25 — Derive function effects once per decision
Historical, not current behavior.

[Roadmap](../../roadmap.md) · [Summary](../../../internal/core/summary.go) · [Tests](../../../internal/core/summary_test.go)

A caller that stores through a pointer and then calls a helper must account for a division inside that helper, even when the quotient is discarded. A wrapper such as `slices.Sort` must account for fuel consumed inside its callees even though the wrapper has no loop. Both questions use the same traversal of validated IR.

## Contract

Validation establishes the body and call references of a child before checking its effects at a call boundary. Rendering starts from a validated root. Each consumer recomputes the summary, including after JSON replay. There is no mutable cache, new wire version or caller-supplied evidence flag.

| Fact | Interpretation |
|---|---|
| Parameters | One entry per IR input. Ordinary values and identity tokens pass by value. A stable borrow admits reads, an exclusive borrow permits writes, and paired snapshots can reflect the same write through either reference. |
| ReadsMemory and WritesMemory | Conservative permissions for caller-visible memory across the entire graph. All borrowed parameters count, even when unused. Both snapshots retain write authority on a read-only path. A private storage copy does not mutate its input. |
| Allocates | The storage model can create or grow backing storage. [M33](milestone-33.md) includes retained concatenations and byte conversions that can allocate. This excludes compiler temporaries and unmodeled runtime allocation. |
| MayPanic | A check can fail, a panic terminator is reachable in the structured tree, or an unwind return carries an active panic. Inspect both entry and step and include discarded checks. |
| MayExhaust | The graph contains a loop or recursion. Self calls have a dedicated reference and need no second traversal. This flag makes no termination claim. |
| ScalarOnly and SingleScalar | The legacy acyclic scalar boundary and the stricter M24 single-result, scalar-body rule respectively. Total helpers must also exclude panics. |

The parameter vector describes the current ABI. The Boolean flags include child effects. The analysis cannot infer which source pointer was written from a pair of final snapshots, or recover a source allocation erased during lowering. Callers requiring finer information must retain it explicitly in IR before relaxing admission.

## Consumers and limits

Direct stores reject fallible helpers after a visible write. Typed loops and snapshot roots check total scalar helpers under the [M24 rules](milestone-24.md). The renderer uses the summary for panic encoding and records panic and exhaustion in the ordinary rendering interface. The unwind adapter carries its own panic flag. Storage keeps its existing optional result for failed checks and exhausted budgets. Representability guards depend on the selected Lean encoding, so each adapter still computes those separately.

No additional Go operation is admitted here. Existing operation semantics, native oracles, executable and quoted Lean models, proof contracts and serialization formats remain in force. The traversal and mapping from the validated IR to effects are trusted.

## Checks

The tests replay serialized programs, compare inferred effects with rendering evidence, add a discarded division to a specialized leaf, and check transitive fuel on the standard library sort wrapper. The M24 boundary test also replaces a nested helper after deserialization and expects validation to reject the graph.

```sh
go test -count=1 ./internal/core -run 'Test(EffectSummary|ComposedHelperBoundary|CompositionOracle|LoopHelperAgreement|UnwindOracle|UnwindBoundary)'
```
