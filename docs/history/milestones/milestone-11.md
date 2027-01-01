# Milestone 11 — Semantic composition, integers and function signatures
Historical, not current behavior.

**In progress** · [Replay instructions](../research/m11/README.md) · [Roadmap](../../roadmap.md) · [Baseline probes](../../../testdata/composition/probes.go) · [Milestone 10](milestone-10.md)

Can Vergo check the following function by combining the rules for a load, unsigned addition, a store and a return?

```go
func Inc(s []uint64, i int, d uint64) uint64 {
    old := s[i]
    s[i] += d
    return old
}
```

On a valid index, the caller receives the **original** value. The final slice has the same length, the indexed value increases modulo 2⁶⁴ and every other element is unchanged. An invalid index panics before any write. An implementation returning the new value must fail even if its final slice is correct.

This is the integration test for the milestone. The compiler should derive the same behavior for an unrelated named slice method and a free function calling a pure arithmetic helper. Adding a selector, a profile or a signature-specific renderer for any example fails the design review.

## Baseline and proof targets

Start from [Vergo 54d050c](https://github.com/nickethier/vergo/tree/54d050ce60bcb0c6c5fb71bf5d21987d4177223c) plus the probe file in this plan. Go 1.26.12 discovery loaded one package with **2 candidates and 10 blockers** on each of linux/386 and linux/amd64. A blocker identifies the first failure. More may appear after it is removed.

| Probe | First M10 result | Required property on both targets |
|---|---|---|
| Count | Candidate | Visible length, including nil and empty inputs |
| Zero | Candidate | Only the selected element becomes zero. Invalid index panics before mutation. |
| Narrow | Unsupported int16 input | Return the low eight bits, including for negative inputs |
| Word | Unsupported uintptr input | Increment modulo the target pointer width |
| Pair | Unsupported int8 input | Preserve signed, unsigned and Boolean values in declaration order |
| Sum | Fixed-width signed arithmetic | Exact int32 addition with wraparound |
| Mask | uint16 bit clear | Clear exactly the selected bits within 16 bits |
| Split | Fixed-width signed division | Exact int64 quotient and remainder, including overflow and zero divisor |
| At | Unsupported Lean interface | Original element on success and panic exactly outside the window |
| Read | Unsupported Lean interface | Return the element and true, or zero and false. Never panic. |
| Flip | Store value restricted | Toggle only bit zero of the selected element. Invalid index leaves memory untouched. |
| Inc | Address operation rejected | Return the old value and establish the full post-state described above |

Run from a checkout containing the fixture. To reproduce the baseline later, build the CLI at the pinned revision and use it against this checkout.

```sh
set -eu
trial=$(mktemp -d)
go build -o "$trial/vergo" ./cmd/vergo
for arch in amd64 386; do
  GOOS=linux GOARCH="$arch" "$trial/vergo" scan --json ./testdata/composition > "$trial/$arch.json"
done
```

The exit target is **12 candidates and 12 proved contracts per architecture**, giving 24 fresh checks. These are new fixture checks, counted separately from bbolt. Freeze the reviewed contracts before writing their proofs. Track each selector and platform independently.

## Scope of the composition rule

For concrete, non-variadic, acyclic functions, compute the boundary from ordered parameter types, ordered result types and observable effects. A caller may use any callee result in a type-correct expression that meets the same effect rules. Avoid a fixed list of accepted tuples or argument positions.

| Boundary | M11 rule |
|---|---|
| Values | All integer types below, bool, existing supported value records and their named equivalents. Preserve package and declaration identity where Go requires it. |
| Parameters | Zero or more values in declaration order. Allow one existing uint64 slice window, including a named slice receiver, plus scalar parameters. Exercise the window in more than one position for reads. Keep the leading-window convention for mutation. |
| Results | Zero, one or multiple explicit value results, including mixed signedness, booleans and records. Preserve grouping across calls and tuple extraction. Represent a pure empty return as unit. |
| Calls | Direct same-package and cross-package helpers, including a helper that may panic. Evaluate arguments and the call once, even when a result is discarded. Propagate the outcome before extracting results. |
| Writes | One exclusive straight-line window. Return final memory separately from the ordered Go results. Retain the original inputs for contracts. Permit computed values built from checked loads, scalars and pure operations. |
| Failures | Preserve bounds, arithmetic and shift failures in execution order. A returned false is a normal value. Distinguish panics, exhausted execution, unsupported source and missing proof evidence. |

Preserve existing profiles that already accept broader shapes, such as two read-only slices. Keep existing pointer receiver restrictions. Leave conditional writes and new pointer receiver signatures to M12, general loops to M13, new element types to M14 and escaping slice results to M16–17. No new allocation, aliasing, dispatch or panic recovery is required.

## Integer semantics

Use the [Go integer operators](https://go.dev/ref/spec#Integer_operators) and [conversion rules](https://go.dev/ref/spec#Conversions_between_numeric_types) as the reference. Complete the runtime integer domain for the M11 boundary. Continue to let Go type checking resolve constants, permitted operations and named types before lowering.

- Cover int8/16/32/64, uint8/16/32/64, int, uint and uintptr. Resolve byte and rune as aliases. Derive widths from target sizes, including uintptr as an integer only. Pointer conversion and address provenance remain excluded.
- Cover comparisons, unary sign and complement, addition, subtraction, multiplication, division, remainder, bitwise operations including bit clear, shifts, min and max. Test compound assignment and increment/decrement through the same operations.
- Truncate to the destination width at each typed operation. Compare and right-shift using the operand's signedness. For conversions, extend according to the source and retain the low destination bits. Test narrowing followed by widening.
- Use quotient truncation toward zero. A nonzero remainder has the dividend's sign. Minimum signed value divided by −1 yields the minimum value with remainder zero. A runtime zero divisor panics. Keep invalid constant expressions as Go diagnostics.
- Check signed shift counts before converting them to natural numbers. Negative counts panic. Counts at least the operand width produce zero except for arithmetic right shifts of negative values, which produce −1. Avoid constructing enormous powers for large counts.

## Implementation sequence

### 1. Freeze behavior and inventory special cases

Capture the probe reports, current model and interface hashes, and existing negative tests. Map restrictions in [lowering](../../../internal/core/load.go), [validation](../../../internal/core/validate.go), [effect checks](../../../internal/core/effects.go) and [layout selection](../../../internal/core/interface.go) to a semantic invariant or a legacy representation. Keep unsupported cases blocked until evaluation and both Lean paths agree.

### 2. Centralize integer facts

Extend [integer.go](../../../internal/core/integer.go) with a single target-aware description of width, signedness, bounds, allowed operations and conversions. Use it for discovery, lowering, validation, evaluation and binder domains. Keep executable Lean and [quotation](../../../internal/core/quote.go) independently checkable. Reuse type facts without deriving one executable expression from the other. Start with Narrow, Word, Sum, Mask and Split.

### 3. Derive a typed call boundary

Build on [RenderInterface and renderPlan](../../../internal/core/plan.go). Separate explicit Go results from synthetic memory and derive panic capability transitively. Classify writes from SSA effects, including when a function returns uint64. Compute the result product once and consume the plan in rendering, quotation, evaluation, contract scaffolding and evidence. Validate serialized plans against the IR. Keep legacy encodings at the boundary where frozen proofs need them.

Use Pair, At and Read to demonstrate that changing a result type or adding a Boolean requires no new layout case. Add tests for pure unit returns, zero parameters, four results, repeated result types, discarded components, record fields and cross-package calls. Require a diagnostic at the offending source operation for unsupported combinations.

### 4. Compose arithmetic with memory versions

Generalize [direct store validation](../../../internal/core/direct_stores.go) from constants and previous loads to typed expressions over available values. Track the memory version at each load. A returned old value may refer to an earlier version. A fresh load after a store must observe the new one. Preserve parallel assignment evaluation order.

For Flip and Inc, establish all possible failures before the first store. Reject a fresh unchecked index, potentially zero divisor, negative shift or fallible helper after a write unless the validator can prove safety. Test a valid first write followed by a failing operation. A panic tag alone cannot establish unchanged memory.

### 5. Remove superseded restrictions and prove reuse

Delete redundant signature predicates and duplicated width tables once the shared rules cover their users. Keep each remaining adapter tied to a documented compatibility constraint. Repeat the integration example under different names in a second package, with named integers and a direct helper. Run the same contract and proof wherever the generated interface is identical. Explain every remaining difference.

## Verification and release gate

1. **Integer matrix.** Generate legal operator/type combinations, every ordered integer conversion pair and mixed-width shift counts. Compare native Go, IR evaluation, executable Lean and interpreted Lean on both architectures. Include minimum, maximum, zero, ±1 where representable, high bits, and shift counts −1, 0, width−1, width, width+1 and maximum. Record case counts, failures and exclusions. Differential tests supplement the universal fixture proofs.
2. **Composition matrix.** Exercise direct returns, tuples, helper calls, value methods and computed stores. Include a guarded invalid index, an unused failing result and a short-circuited failing expression. Require positive examples to pass scan, emit, authoring, verify and status. Require late faults, escaping addresses and multiple writable windows to remain blocked.
3. **Challenge the evidence.** Change signed comparison to unsigned, swap tuple components of the same type, return the updated value from Inc and drop a bounds check. For supported source mutations require stale receipts, fresh translation agreement and failure of the frozen property with a native witness. Corrupt one translation and then both to test agreement and the independent oracle. Reject inconsistent serialized width, result order and effect metadata.
4. **Preserve existing work.** Run [scripts/verify.sh](../../../scripts/verify.sh) uninterrupted with Lean 4.22.0 and Go 1.26.12. Replay four self-checks, 44 standard-library targets, the signed matrix, 64 frozen models and 24 historical sessions with edits. Replay the [M10 benchmark](../research/m10/README.md) and full 57-target bbolt manifest on both widths. Require 114 fresh checks and all six Pgids composition checks. Record any model drift and its reviewed migration before accepting a new baseline.
5. **Publish results.** Report pinned commits, commands, platform-specific counts, wall time, peak memory, trusted assumptions and remaining blockers. Keep discovery, translation validation, property proofs and differential cases in separate totals. Close M11 only after the 24 new checks and the regression gate pass.
