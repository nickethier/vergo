# Milestone 13 — General control flow
Historical, not current behavior.

[Roadmap](../../roadmap.md) · [Conformance suite](../../../testdata/conformance/m13_control_flow/) · [Testing and CI](../../testing-and-ci.md)

A loop can run out of budget even when it always terminates. The [Countdown contract](../../../testdata/conformance/m13_control_flow/verify/Countdown.lean) proves the difference for a 32-bit counter and a 64-bit accumulator.

```go
func Countdown(n uint32, x uint64) uint64 {
    for n != 0 {
        n--
        x++
    }
    return x
}
```

The model visits the loop header exactly n + 1 times, counting the final exit test. Every smaller budget yields `.exhausted`. Every sufficient budget yields `.done` with x + n modulo 2⁶⁴. The [proof](../../../testdata/conformance/m13_control_flow/verify/CountdownProof.lean) uses induction on fuel and generalizes both live values. It covers the full input domain without executing billions of iterations.

## From Go control flow to a transition

[Lowering](../../../internal/core/load.go) finds headers from edges back to a dominating block. The [planner](../../../internal/core/loop_plan.go) treats each header as a point where execution can pause. It orders headers by dominance, builds a binary tag when there is more than one header and computes the live values needed on resumption.

- A phi selects an incoming operand on the edge that entered the header. All operands are evaluated against the previous state before any slot changes. This preserves swaps and distinct updates on continue paths.
- Values computed outside an inner loop survive it when still needed. Input arguments and constants remain available directly. Slots can be shared by same-typed values that are never live together. A stateless single loop carries one inert bit.
- Entry and each header lower to acyclic branches ending in a transition, return or panic. The first entry costs no fuel. Each execution of a header consumes one visit. Returning before reaching a header therefore succeeds with zero fuel.
- The [validator](../../../internal/core/validate.go) checks slot types and arity, allowed effects and path-local checks for reads and arithmetic. A check in a sibling branch or a prior iteration cannot authorize a new read. The same checks apply after a JSON round trip.
- Analysis and expansion are bounded. Unsupported control flow and excessive expansion are extraction failures. Neither is an execution result.

The new version 3 IR uses the auto profile for integer and Boolean state, scalar results and at most one stable read-only uint64 slice. Existing byte, scan, search and writable models keep their compatibility layouts. Generalized writes, pointer effects, arbitrary callees and irreducible cycles remain outside this extension.

## What Lean establishes

The generated `implementation` and `interpreted` functions accept the Go arguments followed by `fuel : Nat`. Their agreement covers **every** fuel value. The generated [implementation_stable theorem](../../../internal/core/fuel.go) proves that any outcome other than exhaustion is unchanged by adding visits. This includes a panic.

A termination claim still needs a proof of sufficient fuel. Specify a concrete bound or a bound derived from the inputs, prove the outcome at that bound and use stability for larger budgets. A single exhausted run is inconclusive. [Spin](../../../testdata/conformance/m13_control_flow/verify/SpinProof.lean) proves the stronger statement that the true branch exhausts **every finite budget**. Its false branch exits after one visit.

The Go evaluator uses 256 visits by default for these loops. Use `core.EvalFuel` to select an explicit budget. The [oracle](../../../internal/core/general_loop_oracle_test.go) includes a terminating 301-visit example. It also checks exhaustion immediately before an invalid read, then observes the fault with one additional visit. The CLI's proof obligations distinguish invariants, decreasing measures and sufficient budgets.

## Reproducible checks

The M12 baseline at fb243ee rejected Sequential and Nested at extraction and Early and BackEdges at Lean layout selection on both widths. The [new manifest](../../../testdata/conformance/m13_control_flow/vergo.yaml) requires six proofs each on linux/386 and linux/amd64.

| Target | Property |
|---|---|
| Sequential | The second loop sees the first loop's accumulator, including skipped bodies |
| Nested | The inner bound depends on the outer index and the accumulator survives both loops |
| Early | Returning in either iteration skips all later updates |
| BackEdges | Distinct updates on continue and fallthrough skip index one |
| Countdown | Exact exhaustion threshold and wrapped sum for arbitrary inputs |
| Spin | Exhaustion for all finite budgets on the true branch, immediate exit on the false branch |

Run from the repository root with a [supported Go version](../../testing-and-ci.md), Lean 4.22.0 and linux/386 execution available.

```sh
go test -count=1 ./internal/core -run 'GeneralLoop|FuelLoop|StructuredLowering'
go test -count=1 ./cmd/vergo -run '^TestAuthorLoopBudget$|^TestConformance$/^m13_control_flow$' -v
```

Discovery rejects a cycle with two entries, an indirect call and a pointer writer. Four mutations change the second loop, inner bound, early exit and continue stride. Each must preserve translation agreement, invalidate receipts and break the frozen property on both widths. Additional [native examples](../../../internal/core/testdata/looporacle/) cover five sequential loops, three nesting levels, rotating signed values, independent sibling loops and a read across an inner loop. Native Go runs on the host with width-independent examples. The IR is extracted for each target. The external benchmark stays on its existing schedule.
