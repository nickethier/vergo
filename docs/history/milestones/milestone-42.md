# Milestone 42 — Tail recursion with explicit fuel
Historical, not current behavior.

[Go functions](../../../testdata/conformance/m42_recursion/probes.go) · [Contracts and proofs](../../../testdata/conformance/m42_recursion/verify/) · [Conformance suite](../../../testdata/conformance/m42_recursion/suite.yaml)

One visit runs one function body, including the final base case. For example, searching [1, 4, 4, 9] for 4 over the whole slice visits windows [0, 4), [0, 2), [0, 1) and [1, 1). Three visits exhaust. Four return index 1.

## What the proofs establish

* Search accepts uint8 bounds on a stable uint64 slice. For any valid half-open window partitioned at a cut into values below the key followed by values at least the key, there is a positive first successful budget at most the window width plus one. Every smaller budget exhausts and every sufficient budget returns the cut. The proof uses decreasing width, checks the midpoint and increment cannot wrap, and verifies conversion to Go int on both targets.
* Even and Odd alternate on a decreasing uint8. The proof for Even covers both phases by induction on fuel. For all n, budgets through n exhaust and larger budgets return whether n is even. The differential test also uses Odd as a separate entry point.

## Extraction boundary

The [SSA pass](../../../internal/core/tail.go) recognizes a direct self call or a cycle of two same-package functions of identical signature. Each body must have a separate base return and every nonbuiltin call must directly supply its block's single return value. The root is a non-generic package function with a scalar result. Scalar arguments update simultaneously. An optional leading read-only slice must pass through unchanged. A Boolean slot selects the body in a pair. No stack or new wire tag is required.

Extraction and tail-position recognition remain trusted. The resulting explicit-fuel loop uses existing validation, execution, quotation and agreement. A syntactic base case alone does not imply termination. Exhaustion gives no result, and the model does not account for host stack limits.

## Checks

The [oracle](../../../internal/core/tail_test.go) runs native Go on linux/386 and linux/amd64, compares fresh and JSON-restored evaluation, then checks executable and interpreted Lean at the required budget and one short. Cases include a late bounds panic and the maximum uint8 count. Boundary tests reject pending arithmetic, changed slices, longer cycles, a missing base return and malformed transition arity. A non-progressing branch exhausts.

The source challenges change the equality boundary and the partner's base result. An [executable-only mutation](../../../internal/core/control_mutation_test.go) skips the phase change and breaks agreement.

With Go 1.26.12 and Lean 4.22.0 on PATH, run

```sh
go test -count=1 ./internal/core -run 'TestTailRecursion|TestControlAgreementMutants/wrong_recursive_phase'
go test -count=1 ./cmd/vergo -run TestConformance/m42
```
