# Milestone 41 — Cross-frame unwinding
Historical, not current behavior.

[Adapted Go example](../../../testdata/conformance/m41_frames/probes.go) · [Lean contract and proof](../../../testdata/conformance/m41_frames/verify/) · [Challenges](../../../testdata/conformance/m41_frames/suite.yaml)

## Which state reaches the caller?

With an initial cell of 9 and an increment of 4, `Across` saves 9 in its named result. Its helper adds 4 before attempting a second write.

| Second destination | Helper before cleanup | After helper defer | After caller recovery defer | Final result |
|---|---|---|---|---|
| Same cell | Store 5, then increment to 6 | 12 | 12 | 1 + 12 = 13 |
| Nil | Fault with 13 in the first cell | 26 | 33 | 9 + 3 + 33 = 45 |

On failure, control skips the caller's explicit return. Direct recovery adds 3 to the saved result and 7 to the cell. The remaining caller defer adds the final cell to the result. The proof covers every initial cell, increment and Boolean flag, with arithmetic modulo 2⁶⁴.

## Scope and trust

The [lowering](../../../internal/core/unwind.go) specializes acyclic chains of direct same-package writers inside the [M22](milestone-22.md) root. The root requires exclusive access to one non-nil uint64 cell. Writers accept bool, uint64 or *uint64 arguments and return no values. A writer can borrow known cells, including aliases, or a nil destination. Each invocation owns its SSA bindings, defer registrations and continuation.

At registration, [typed frame slots](../../../internal/core/frame_binding.go) freeze value arguments and preserve the identity of captured cells. Each deferred closure gets a fresh frame when it runs. A local allocation gets a distinct identity on each invocation even when two registrations use the same closure. Only the addressed store crosses the return edge, together with the active panic and its source location.

A nil load or store in a writer starts unwinding at the faulting instruction. After the writer's defers, an active panic skips the caller's normal continuation and transfers control to its defers. A frame with no defers propagates the panic to its caller. Local recovery resumes the caller immediately after the call. A runtime fault compares unequal to nil and fails a uint64 type assertion. An explicit uint64 panic carrying zero succeeds at that assertion.

Only a directly invoked anonymous defer may recover. Unrecovered runtime faults cannot use M22's numeric payload and fail extraction. Calls from deferred bodies other than direct recovery, nested panics, nested defer registrations in a deferred body, recursion, generic helpers, loops and other implicit faults remain outside this rule.

SSA construction, call specialization, address tracking and unwind order are trusted. The existing unwind IR records the resulting branches and four-component outcomes. Lean checks agreement of the executable and quoted IR separately from the algorithm proof.

## Replay

The [oracle](../../../internal/core/unwind_frames_test.go) compares 24 native observations per architecture with fresh and JSON-restored evaluation and both Lean definitions. Changing the executable recovery increment from 7 to 8 breaks agreement with the fixed quotation. The two source challenges change the helper cleanup and the caller result separately. Both violate the 45 and 33 observation above. Additional tests cover a nil read, local recovery and explicit panic with zero.

The [writer chain](../../../internal/core/testdata/unwindchain/chain.go) adds 16 native observations per architecture. It covers a normal return, a nil destination and explicit panics including zero. The innermost writer updates the shared cell before unwinding through a helper with no defers. The outermost defer combines its original argument with the current cell after recovery, exercising both capture timing and LIFO order.

With Lean on PATH and linux/386 execution enabled, run

```sh
go test -count=1 ./internal/core ./cmd/vergo -run 'TestUnwind|TestWriter|TestConformance/m(22|41)'
```
