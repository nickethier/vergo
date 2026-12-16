# Milestone 39 — Mutable closures

[Go probe](../testdata/conformance/m39_closures/probes.go) · [Contract and proof](../testdata/conformance/m39_closures/verify/) · [Suite](../testdata/conformance/m39_closures/suite.yaml)

Observe(4, 8, 2) returns (7, 11, 9). The first pair adds 2 to 4, then increments the same cell to 7. Interleaved calls on the second pair take 8 to 11. The last call on the first pair resumes at 7 and adds 2 again. The previously returned 7 stays unchanged.

## Claims and trusted steps

The contract quantifies over all three uint64 inputs, with arithmetic modulo 2⁶⁴. It specifies the three observations as a + step + 1, b + 2 + 1 and the first observation plus step. The proof reduces the executable definition. The independent agreement theorem compares that definition with the interpreted quotation. Neither theorem checks the Go frontend.

[Lowering](../internal/core/factory.go) trusts Go typing and SSA, checks the allocation, initialization, closure bindings and uses, then inlines each invoked body in instruction order. The factory call identifies a private cell in the path's existing SSA environment. Both result projections refer to that key, even when another call has an equal seed. A store replaces the current expression and leaves previous reads intact. Only ordinary scalar expressions survive into the IR. There is no caller-visible allocation, new wire format, dynamic call or fuel cost.

## Scope

The caller uses the value interface and one SSA block. The same-package factory takes a uint64 seed and returns two literals capturing the same initialized cell. Each called literal has a single block, takes zero or more uint64 arguments and returns one uint64. It may load and store the cell and use addition and subtraction. Discarded call results still execute. Uncalled bodies need no effect model.

[Negative probes](../testdata/conformance/m39_closures/rejected.go) cover two separate cells in a factory, forwarding a closure, a branching caller and a potentially faulting division with an unused result. Standalone function-valued roots remain unsupported, as do indirect dispatch, nested calls in these literals and escaping the pair beyond the caller.

## Replay

The [oracle](../internal/core/factory_test.go) compares 27 native observations per architecture with evaluation before and after JSON serialization and both Lean definitions. Cases include equal seeds, zero steps and unsigned wraparound. Substituting the second seed for the first in the executable alone breaks agreement. Separately, the original proof fails for each source mutation. On (4, 8, 2), subtraction changes the first observation to 3 and calling the wrong increment changes the second to 8.

Run with Go 1.26.12, Lean 4.22.0 and support for linux/386 and linux/amd64 binaries.

```sh
go test -count=1 ./internal/core -run 'TestFactory|TestClosure|TestSearchCallback'
go test -count=1 ./cmd/vergo -run TestConformance/m39
```
