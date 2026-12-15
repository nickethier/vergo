# Milestone 12 — Conditional receiver mutation

**Proposed** · [Roadmap](roadmap.md) · [Milestone 11](milestone-11.md) · [Testing and CI](testing-and-ci.md)

Can Vergo prove what a caller receives **and** what remains in a record when only one branch writes it? Complete this milestone when the same compiler rules prove an increment that returns the previous count and the actual bbolt statistics accumulator on linux/386 and linux/amd64.

## Two contracts drive the design

### A caller can keep the old value

```go
type Counter struct {
    N   uint64
    Tag uint16
}

func (c *Counter) IncIf(enabled bool) uint64 {
    old := c.N
    if enabled {
        c.N++
    }
    return old
}
```

For every input, the result is the initial N and the final Tag equals the initial Tag. When enabled, final N is initial N plus one modulo 2⁶⁴. Otherwise the entire record is unchanged. Prove one relation over the input, explicit result and complete output record. In particular, starting at maximum with enabled true must return maximum and leave zero.

### A real accumulator continues after the branch

Use [BucketStats.Add](https://github.com/nickethier/bbolt/blob/114132b82d35d8eefcf733ddfb20cc4989bbbe95/bucket.go) in package `go.etcd.io/bbolt`. The argument is a by-value copy of BucketStats. There is no explicit Go result. Freeze a field-by-field Lean specification independent of the generated store sequence.

| Fields | Required final value |
|---|---|
| BranchPageN, BranchOverflowN, LeafPageN, LeafOverflowN, KeyN | Each initial field plus the matching argument field, wrapped to target int |
| Depth | Signed maximum of the two original depths |
| BranchAlloc, BranchInuse, LeafAlloc, LeafInuse, BucketN, InlineBucketN, InlineBucketInuse | The same per-field addition on both paths |

Quantify over all representable ints, including negative inputs. Specify addition by reducing the mathematical sum modulo 2^w and interpreting the high bit as sign, with w derived from the selected target. No nonnegative or no-overflow premise. The first five updates must survive both paths and the last seven must execute exactly once. A proof of Depth alone misses both failure modes.

## Scope and assumptions

- One non-nil, exclusively borrowed pointer receiver on a supported named record. Check every use of its address before erasing pointers. Expose the caller assumptions in authoring and evidence.
- Admit acyclic branches, nested diamonds, ordinary jumps, predecessor-selected values and early returns. Permit direct field loads, repeated direct stores, comparisons and total typed arithmetic. Accept scalar and snapshot-safe by-value record parameters, including the receiver's own value type. Preserve existing direct whole-field replacements.
- Derive ordered explicit value results from the existing acyclic value boundary. Append exactly one receiver snapshot. A method may return without writing on some paths. Require at least one reachable receiver store for the writer classification.
- Keep the first extension panic-free. Reject potentially failing operations in newly admitted receiver writers, even before a store. Preserve existing slice and read-only behavior. Allow target-width wrapping. Distinguish arithmetic bookkeeping checks from operations that can actually panic.
- Defer loops to M13, pointer identity, aliases and nil behavior to M16, and partial writes on panic to M22. Exclude receiver escapes, calls in these writers, calls to writable methods, nested pointer writes, conditional slice writes and multiple mutable objects. No new profile or selector dispatch.

## What changes in the compiler

Reviewed against [Vergo 88e2ec4](https://github.com/nickethier/vergo/tree/88e2ec41f6e8dcc1c716d9a9814790c4faaaffd9). The following are code findings. Capture exact scan diagnostics during implementation.

| Current constraint | Consequence | Change |
|---|---|---|
| [load.go](../internal/core/load.go) selects a writer by zero results and replaces its result list | IncIf goes down the read-only path and would lose its return type | Classify from receiver uses and append the state type to the explicit types |
| [receiver_writes.go](../internal/core/receiver_writes.go) requires one block, limited operands and a record argument used for replacement | Add needs to read fields from a record argument and compare signed depths | Separate address safety from value typing and control flow |
| [records.go](../internal/core/records.go) updates immutable bindings but logs stores globally | Sibling stores can appear to execute together | Attach ordered stores to the branch or return node that ends their straight-line segment |
| [validate.go](../internal/core/validate.go) and validateReceiverWrites expect a global log and a single return | A valid no-write exit cannot be distinguished from a missing effect | Replay each root-to-exit path and check its final slot |

### 1. Classify effects before selecting a signature

Walk reachable SSA uses, following direct field addresses to their consumers. Distinguish stores through the receiver from local copies and unrelated stores. Reject unknown pointer uses at their source location. Keep existing read-only analysis for nonwriters. Validate parameters by value type, independently of whether a store consumes the argument. Handle SSA spills for by-value arguments only through existing nonescaping local-record rules.

Use one result-layout helper shared by lowering, validation and [render planning](../internal/core/plan.go). For a writer with k Go results, slots `[0,k)` retain declaration order and slot k is input zero's record type. Derive the split from the effect and arity, including when an explicit result has the receiver type. The return walker already appends the current receiver. Preserve the existing zero-result writer encoding and avoid introducing an extra unit.

### 2. Carry the current snapshot down each path

Reuse the existing structured [Node tree](../internal/core/ir.go) and cloned SSA environments. Collect ordered field updates alongside the current segment's checks. Carry both across an unconditional jump. At a conditional, seal the segment, evaluate the guard against its current bindings and start two independent store lists. Never share a mutable slice backing array between sibling logs.

The existing walker visits a shared continuation once per predecessor. Resolve phi inputs on the incoming edge and keep the corresponding receiver binding through that continuation. This implements the join without a new conditional expression or CFG engine. For IncIf, the true exit returns old and the updated record. The false exit returns old and the original record. A load after the join sees the selected version. Previously captured values stay bound to their original expressions.

Charge expanded paths, expression depth and store operands against existing limits during construction and validation. Test a chain of diamonds at and beyond the budget. Reject overflow with a diagnostic. Revisit shared continuations with M13 if expansion becomes limiting.

### 3. Validate each exit independently

Use one replay routine for legacy and new writers. Adapt the existing program-level log to a single return segment for historical straight-line models. Use IR version 2 with node-local stores for new writer shapes, including straight-line writers with explicit results. Keep version 1 for existing shapes. Reject mixed encodings, unknown versions, stores on nonwriters, and conflicting read-only or slice flags. Keep historical bytes stable. Ensure older readers reject the new encoding.

Start with input zero. For each segment, validate the destination field, declared type, operand, permitted operation and dominating checks. Apply updates in order to a fresh field vector. Pass the result independently to both children. At each return, type-check all Go results and compare the reconstructed record with the final slot, including the identity case. Count stores across the tree, never require a store per leaf. Reject panic, loop and unsupported call nodes in this boundary.

Store operands are resolved expressions. Replay checks their consistency with the final record. It cannot establish that a consistently mistranslated operand or guard matches Go. Keep native differential checks and source mutations for that trust boundary.

### 4. Exercise the complete interface

Use the existing evaluator, executable Lean renderer and independent quotation of branches and products. Audit layout selection, signed int domains, contract templates, source-linked obligations, serialized evidence and status. Verify that all expose the original receiver, ordered Go results and final receiver consistently. Bind branch placement, field order, target width and effects into evidence. Avoid deriving one Lean translation from the other.

## Delivery and verification

| Step | Deliverable | Exit condition |
|---|---|---|
| A. Baseline | Capture both widths, current blockers, old writer hashes and frozen contracts | Reproduce the two missing capabilities and pin unaffected examples |
| B. Results | Effect classification and shared layout | Straight-line increment returns old, stores new and preserves Tag. Existing setters and read-only methods retain their interfaces |
| C. Branches | Segment logs, replay, budget tests and both Lean paths | IncIf and a two-arm update pass. Tampered IR fails before rendering |
| D. Composition | By-value records, signed counters, reuse and challenge cases | All local contracts and mutation challenges pass on both widths |
| E. Integration | Real Add contract, proof, replay instructions and results | Two fresh Add checks plus unchanged historical gates. Record exact revisions and remaining blockers |

### Local conformance suite

Follow [the existing convention](testing-and-ci.md) in `testdata/conformance/m12_conditional_mutation/`. Include go.mod, suite.yaml, vergo.yaml, Go examples, frozen contracts and proofs. Proposed minimum is five proved targets per architecture.

| Probe | What it isolates |
|---|---|
| Counter.Inc | Straight-line writer with explicit prior value |
| Counter.IncIf | Identity path, wraparound and preserved Tag |
| Counter.Adjust | Both arms write N, then read it after the join. Return old and new in order |
| Stats.Accumulate | Smaller signed sum/max/sum example with a by-value peer and distinct sentinels |
| Second-package Ledger.Apply | Reordered fields, nested condition, early no-write return and repeated writes on the taken path |

List expected blocker codes for escape, alias, loop, late division, negative-capable shift and a second mutable object. Assert source sites in focused tests. Exercise both Go versions in the [CI matrix](testing-and-ci.md). Set the suite name to `m12_conditional_mutation`. Run locally with Lean available for the final command.

```sh
go test -count=1 ./internal/core -run 'Receiver|Record'
go test -count=1 ./cmd/vergo -run '^TestConformance$/^m12_conditional_mutation$/^scan$'
go test -count=1 ./cmd/vergo -run '^TestConformance$/^m12_conditional_mutation$' -v
```

- Compare native Go, IR evaluation, executable Lean and interpreted Lean on both widths. Cover both branches, equal depths, signed extrema, MaxInt32 + 1, uint64 wrap, distinct field sentinels and randomized records. Add branch shapes to the existing fuzz seeds.
- Corrupt serialized IR by moving a store across arms, dropping the post-state, changing a field type, mixing encodings and deleting the only store. Reject inconsistent forms. Swap same-typed explicit results in one renderer and require translation validation to fail.
- Challenge the frozen properties with supported source edits. Return updated N for enabled input 7, corrupt Tag on the disabled path, reverse the depth comparison for depths 2 and 5, and skip a suffix update with a nonzero argument. Require a passing original witness, failing mutant witness, stale receipt, fresh translation agreement and failed original proof. Changing `<` to `<=` in the maximum update is observationally equivalent and makes a useful positive control.

### External benchmark and release

Keep [the frozen benchmark](../scripts/verify-bbolt.sh) pinned at 114132b8. Its [matrix](../research/m8/matrix.py) assumes the internal/common package. Add lives in the root package. Run Add separately against a clean temporary checkout of the same source with a dedicated manifest and reviewed Lean files overlaid for verification. Use package, selector and architecture as the key. Keep replay materials in Vergo and run the additional check alongside the nightly or on-demand benchmark. No bbolt source change is required.

Require **10 fresh local fixture checks**, **2 fresh real Add checks** and the **114 historical bbolt checks** separately. Require translation_validated, model_proved and fresh for each new target and platform. Preserve M11's 28 fixture checks, existing mutation challenges and Pgids composition checks. Use PR CI for the supported Go matrix and current stdlib, then record the full nightly or dispatched replay against the release candidate. Report toolchains, source and proof identities, measured counts, time, peak memory and exclusions. Treat unsupported extraction, budget exhaustion and proof failure as distinct outcomes.
