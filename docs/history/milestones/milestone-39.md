# Milestone 39 — Mutable closures
Historical, not current behavior.

[Go probes](../../../testdata/conformance/m39_closures/probes.go) · [Contracts and proofs](../../../testdata/conformance/m39_closures/verify/) · [Suite](../../../testdata/conformance/m39_closures/suite.yaml)

Each factory call creates a fresh counter. The two closures returned by one call share the counter. The first closure changes it by a supplied step. The second increments it by one. Results already returned from either closure retain their values.

## Claims and trusted steps

`Observe(4, 8, 2)` returns `(7, 11, 9)`. One pair adds 2 to 4 and then increments the same cell to 7. An interleaved call sequence on a second pair takes 8 to 11. The final call on the first pair resumes at 7 and adds 2 again.

`Adjust` exercises two independent decisions inside mutable closures. Each closure adds the step if its counter is smaller than the step and subtracts it otherwise. The function saves the first adjusted value, discards the second result and increments both cells through the sibling closures. For example, `Adjust(2, 8, 4)` returns `(6, 5, 7)`. This checks that each return path resumes with its own updates, including the write from the discarded call.

Both contracts quantify over all three uint64 inputs with arithmetic modulo 2⁶⁴. The proofs reduce the executable definitions, splitting on the comparisons in Adjust. The independent agreement theorem compares each executable definition with its interpreted quotation. Neither theorem checks the Go frontend.

[Lowering](../../../internal/core/factory.go) trusts Go typing and SSA. It checks allocation, initialization, closure bindings and uses. Both projections bind the same [live cell](../../../internal/core/frame_binding.go) keyed by the factory call. Immutable captures and value receivers use frozen operands. The ordinary SSA walker lowers each invoked body. Each exit resumes the caller with a path-local copy of its bindings, replacing the captured cell and binding the returned value. Only ordinary scalar expressions and branches survive in the IR.

## Scope

The caller uses the value interface and one SSA block. The same-package factory takes a uint64 seed and returns two literals capturing the same initialized cell. Each called literal has acyclic control flow, takes zero or more uint64 arguments and returns one uint64. It may load and store the cell, add, subtract, compare and branch. Uncalled bodies need no effect model.

[Negative probes](../../../testdata/conformance/m39_closures/rejected.go) cover two separate cells in a factory, forwarding a closure, a branching caller, a loop in a literal and a potentially faulting division with an unused result. Standalone function-valued roots remain unsupported, as do nested calls in these literals and escaping the pair beyond the caller.

## Replay

The [oracle](../../../internal/core/factory_test.go) compares 27 native observations per function and architecture with evaluation before and after JSON serialization and both Lean definitions. Cases include equal seeds, zero steps and unsigned wraparound. Substituting the second seed for the first in the executable alone breaks agreement. Separate source challenges change addition to subtraction, increment the wrong cell and change the comparison at equality. Each changes a native witness and invalidates the original proof.

Run with a supported Go release, Lean 4.22.0 and support for linux/386 and linux/amd64 binaries.

```sh
go test -count=1 ./internal/core -run 'TestFactory|TestClosure|TestSearchCallback'
go test -count=1 ./cmd/vergo -run '^TestConformance$/^m(20|38|39)_'
```
