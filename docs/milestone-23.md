# Milestone 23 — Semantic consolidation and compositional correctness

[Roadmap](roadmap.md) · [Testing and CI](testing-and-ci.md) · [Proof guidance](obligations.md)

## Regression to preserve

```go
func Mixed(xs []uint64, a, b int) int {
    if "abc"[b] == 'x' {
        return 0
    }
    return a + b
}
```

At the target's maximum int and b = 1, the index is valid and the sum is the target's minimum int. The original evaluator rejected this operation even though both Lean paths agreed with Go. A test that only compares the two Lean definitions misses this bug. An invalid string index must still fail before evaluating the sum.

## Review order

Each phase builds on the preceding change. Keep the existing contract interfaces and reject unsupported combinations during the migration.

| Phase | Implementation goal | Acceptance check |
|---|---|---|
| 23.1 | Give ordinary Go operations target-width arithmetic independent of incidental signature shape. Isolate historical proof restrictions. | Compare boundary arithmetic with and without an unused slice and a string read on both targets. |
| 23.2 | Resolve concrete signatures before choosing the entry model in discovery and loading. | The default instance of a generic Boolean-key map and its concrete equivalent are both discoverable. Invalid defaults stay blocked. |
| 23.3 | Preserve expression and call identity across serialized IR and validate check dominance before rendering. | Reload checked arithmetic and calls, reject missing or branch-local checks, and preserve distinct call sites. |
| 23.4 | Classify operation effects consistently and carry source sites into obligations. | Inventory storage allocation, windows, head reads and growth. Resolve unwind exits to source. |
| 23.5 | Share SSA traversal and scalar lowering where execution rules coincide. | Exercise common operations in several supported contexts. Retain local ownership, alias and unwind rules. |
| 23.6 | Separate serialized schema selection from semantic capability queries. | Replay earlier encodings and reject inconsistent combinations. |
| 23.7 | Describe successful returns, panic, observable post-state and exhaustion consistently. | Compare outcomes for ordinary and mutating calls, explicit panic with a zero payload, recovery and insufficient fuel. |

## Trust and compatibility

Keep the executable Lean renderer and quotation independent. Use native execution to challenge rules shared by both. Equivalent functions should retain their observations after changing a parameter name or adding an unused input, introducing an identity helper or closure, selecting a generic instance, or encoding and decoding their IR. Compare only supported combinations and distinguish an unsupported translation from an execution outcome.

A failed proof or exhausted budget is inconclusive. A model with no observable post-panic state cannot imply that memory was unchanged. Keep earlier restrictions where the representation cannot express the observation. This milestone does not add arbitrary heap aliases, nested panic recovery or concurrent execution.

Run the fast compiler suite on both supported Go releases, the focused native and Lean oracles on linux/386 and linux/amd64, and the existing conformance and standard-library proof jobs in CI. Keep external pilot expansion separate.

## Replaying serialized IR after 23.3

Each call and mutable slice store has a unit-local occurrence number in `Expr.Site`. The first site uses the JSON default of zero. Uses must match the checked operation, including its operands, and the check must dominate the use on the same path and iteration. Two equivalent calls can therefore bind different results. Pure operations use structural equality.

Earlier JSON with multiple unnumbered effects in one unit is ambiguous. Re-extract those programs from Go before replaying them. Vergo rejects duplicate sites instead of guessing which operation produced a result. As with any IR change, regenerate evidence for changed digests. Source locations remain extraction metadata.
