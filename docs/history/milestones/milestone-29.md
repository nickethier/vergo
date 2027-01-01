# Milestone 29 — One fuel budget across a loop call
Historical, not current behavior.

[Roadmap](../../roadmap.md) · [Go source](../../../testdata/conformance/m29_fuel/probes.go) · [Contract](../../../testdata/conformance/m29_fuel/verify/Repeat.lean) · [Proof](../../../testdata/conformance/m29_fuel/verify/RepeatProof.lean)

In `Repeat(n, x)` each outer iteration calls `Advance(2, x)`. One outer visit enters the helper. Two inner visits increment the accumulator. A third inner visit exits the helper and finishes the caller's iteration. The final outer test costs one more visit.

The Lean contract proves that for all uint8 counts, uint64 seeds and natural budgets, the first successful budget is **4n + 1**. Every smaller budget exhausts. Every sufficient budget returns x + 2n modulo 2⁶⁴. Exhaustion makes no claim about termination. A skipped call consumes no inner fuel. A call with an unused result still consumes its visits.

## Lowering and evidence

The [lowering pass](../../../internal/core/loop_call.go) validates the helper separately and checks its [effect summary](../../../internal/core/summary.go). It joins the two sets of typed slots using one Boolean to select the active frame. Caller slots stay fixed throughout the inner loop, so pure argument expressions have the same values at every use. The last inner visit substitutes the result at every use and resumes the caller at the original call site. All slot updates still happen simultaneously.

The resulting program uses the existing explicit-fuel IR. One transition ends at the next actual loop header or the root return. The evaluator, executable Lean and quoted interpreter need no additional budget rules. JSON replay revalidates the combined program. Fusion is a trusted extraction step. Agreement covers the combined machine. The same-package helper is covered by source evidence and its lowered body by the root IR digest. It has no separate callee namespace or agreement theorem.

## Boundaries and checks

Both functions use typed loops. The root has one call site in its step and no other ordered checks. The same-package, non-generic scalar helper has an unconditional transition into the loop, a single return site, one result, no ordered checks and no nested calls. Multiple sites, fallible helpers, recursive calls, writable memory and calls from entry are outside this rule. Existing legacy proof adapters retain their own execution conventions.

The [native oracle](../../../internal/core/testdata/looporacle/calls.go) exercises an input-dependent inner count, skipped calls, zero trips, wrapping arithmetic, repeated use of a result and a discarded result. Its fixed-width Go results are compared with both target widths, fresh and restored IR, and selected Lean executions. A source challenge changes the increment while keeping the contract. A separate renderer challenge shortens the inner loop and checks that agreement fails.

Run with Lean on PATH.

```sh
go test -count=1 ./internal/core -run 'TestLoopCall|TestComposedHelperBoundary|TestControlAgreementMutants/short_inner_loop'
go test -count=1 ./cmd/vergo -run 'TestConformance/m29'
```
