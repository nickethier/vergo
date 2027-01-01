# Milestone 24 — Composing memory, control flow and helper calls
Historical, not current behavior.

[Roadmap](../../roadmap.md) · [Go examples](../../../testdata/conformance/m24_composition/probes.go) · [Contracts and proofs](../../../testdata/conformance/m24_composition/verify/) · [Test suite](../../../testdata/conformance/m24_composition/suite.yaml)

## The question

Can a programmer extract a wrapping increment into a function without losing the ability to verify the caller? Consider two pointers to cells, each with one uint64 field.

```go
func Advance(x uint64) uint64 { return x + 1 }

func Update(a, b *Cell, enabled bool) uint64 {
    if a == nil || b == nil {
        return 0
    }
    if enabled {
        a.N = Advance(a.N)
    }
    return Advance(b.N)
}
```

When both pointers name one cell initially containing 7, an enabled update stores 8 and returns 9. Two distinct cells initially containing 7 yield a return value of 8 and final contents of 8 and 7. The second call must see the store through an alias, and it must leave memory alone.

Before this milestone the pointer frontend rejected the call. A conditional map update stopped at the first branch. A scalar countdown with the same helper selected a legacy loop layout without a compatible Lean interface.

## Implementation plan and acceptance criteria

| Stage | Shared rule | How to challenge it |
|---|---|---|
| 1. Admit calls | Validate direct scalar call graphs transitively. Keep argument evaluation, site numbers and source locations in the existing call IR. | Replace a nested helper in serialized IR with a same-signature function that can divide by zero. |
| 2. Carry memory | Resolve scalar joins against the incoming edge. Fork snapshots, presence facts and prior writes at branches. Use the same identity partition for nil and alias tests. | Exercise disabled nil writes, a missing key, a stored zero, overflow, two independent cells and an aliased observer. |
| 3. Compose loop proofs | Plan the caller and helpers with matching machine types. Use callee agreement in entry and step proofs. Charge only visits to loop headers. | Shorten fuel by one visit, remove a helper from the executable step, and compare with the fixed quotation. |
| 4. Replay evidence | Retain the full callee tree in model receipts and validate the recorded domains and effects. | Change the Go helper body, require stale evidence and verify that the original contract fails after successful translation. |

## What the proofs cover

| Target | Quantified behavior |
|---|---|
| Tick | Return the prior Boolean-key count. Increment only when enabled. Read zero on a nil map and panic only on a nil write. Preserve the other key and reflect writes through a shared observer. |
| Update | The pointer example above for all identities, snapshots and flags, including nil inputs and wraparound. |
| Repeat | For any uint8 counter n and uint64 seed, at most n header visits exhaust fuel. Every larger budget returns seed + n modulo 2⁶⁴. |
| Score | Read the first two bytes and increment the seed once per nonzero byte. With at least three visits, a short slice panics and every longer slice returns the count plus the seed modulo 2⁶⁴. |

The [native oracle](../../../testdata/conformance/m24_composition/native_test.go) supplies 70 observations per architecture. The [differential test](../../../internal/core/composition_oracle_test.go) checks fresh and JSON-restored IR, then compares both Lean definitions with native results. For Score, a short budget can exhaust before a bounds fault. The oracle checks both sides of that boundary. Native observations sample the domain. The Lean contracts quantify over it.

## Scope and trust

The original milestone 24 edges call package functions with scalar arguments and one scalar result. A helper can branch, call other total helpers or use a concrete generic specialization. Validation rejects loops, recursion, memory access and possible runtime faults in the helper graph, including unused calls. The caller retains all memory. Calls cannot consume additional loop fuel or fail after a visible write. Existing scan and sorting proof adapters remain separate.

Boolean-key maps retain the uint16 and uint64 payload domains. Scalar joins and early returns are supported. Milestone 24 excluded iteration, map-valued joins, allocation, escaping references, cyclic map updates and a possible nil-map write after a committed update. [Milestone 26](milestone-26.md) admits Risky and LateWrite from the [original rejection probes](../../../testdata/conformance/m24_composition/rejected.go) by recording memory on panic. [Milestone 30](milestone-30.md) admits Cycle with explicit loop fuel.

Extraction, specialization and the mapping of SSA paths to snapshots remain trusted. The executable and quoted Lean traversals are separate. A source mutation tests the contract, while a renderer mutation tests agreement. Proof receipts retain the memory assumptions and helper interfaces.

## Replay

Use the [supported toolchains](../../testing-and-ci.md) with Lean on PATH and linux/386 execution available.

```sh
go test -count=1 ./internal/core -run 'Test(CompositionOracle|ComposedHelperBoundary|MapBranchComposition|LoopHelperAgreement)|TestControlAgreementMutants/skipped_loop_helper'
go test -count=1 ./cmd/vergo -run 'TestCompositionReceipt|TestConformance/m24'
```
