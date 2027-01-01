# Milestone 7 — Verify bbolt page classification
Historical, not current behavior.

**Original plan.** [Results](milestone-7-results.md) · [Pilot](../early/bbolt-pilot.md) · [Renderer results](milestone-6-results.md) · [Module workflow](../../modules.md)

## Outcome

A maintainer can prove that bbolt accepts exactly four page flags, rerun the proof after an equivalent change and see a concrete failing input when a mixed flag is admitted. Use the installed Vergo CLI on unchanged Go files. No wrapper functions, copied predicates, package allowlists or special renderer cases.

For every non-nil, stable Page receiver with any representable ID, count and overflow, IsValidPage returns true exactly when flags is in **{0x01, 0x02, 0x04, 0x10}**. Freeze these literals in a reviewed Lean specification independent of the implementation constants. They represent branch, leaf, meta and freelist. A combined flag such as 0x03 and an unassigned single bit such as 0x08 must both fail.

This is a claim about the header decision in the generated model. It does not establish safe decoding of mapped bytes, page integrity, transaction isolation or crash recovery.

## Baseline and release targets

Pin [bbolt dd14c15](https://github.com/nickethier/bbolt/tree/dd14c152b0da15b6d1568e146295dfdd57906cff) and Vergo b371369. Use Go 1.26.12 and Lean 4.22.0. Repeated scans on linux/386 and linux/amd64 each loaded 14 packages without errors. Of 561 declarations, only NewInBucket rendered. First blockers were 364 receivers, 132 arguments, 42 results, 21 signatures and one unselectable declaration. Receiver counts include many methods that will still require unsupported effects.

| Stage | Required targets in internal/common | Property | Cumulative checks across two widths |
|---|---|---|---:|
| Baseline | NewInBucket | Both header fields preserve every input bit | 2 |
| Read-only receiver | InBucket.RootPage and InBucket.InSequence | Project the right field for every header, including inline root zero | 6 |
| Unsigned 16-bit fields | Page.IsBranchPage, IsLeafPage, IsMetaPage and IsFreelistPage | Each recognizes exactly its assigned literal | 14 |
| Composition | Page.IsValidPage | Exact set membership independent of all other fields | 16 |

Require eight distinct proved targets and at least eight scan candidates per architecture, with no loss of the existing constructor. Report other candidates individually. Page.Id, Flags, Count and Overflow are useful stretch proofs, bringing the total to 24 checks. Defer Meta.IsFreelistPersisted until nested receiver support has its own review.

## Findings from the pinned source

- [InBucket](https://github.com/nickethier/bbolt/blob/dd14c152b0da15b6d1568e146295dfdd57906cff/internal/common/bucket.go) isolates the pointer problem. Both fields already have supported widths. The getters lower to FieldAddr followed by a load. Setters use the same address operation followed by a store.
- [Page](https://github.com/nickethier/bbolt/blob/dd14c152b0da15b6d1568e146295dfdd57906cff/internal/common/page.go) has a named uint64 page ID, two uint16 fields and uint32 overflow. Each classifier loads flags and compares against a constant. IsValidPage passes the same pointer into four static calls with conditional branches and a Boolean phi. The inspected SSA was identical on both widths.
- Native probes tried all 65,536 flag values with ID 3, count 0 and overflow 0. Both widths accepted exactly the specified set, including after swapping branch and meta checks. Testing branch membership with a bit mask admitted 0x03. All seven methods above panicked on nil receivers on both widths. These probes establish witnesses. The remaining header fields must be universally quantified in Lean.

## Design decisions

### Admit one read-only receiver

Start with declared, non-generic pointer methods on named flat records containing only supported scalar fields. Limit initial entry points to acyclic, zero-explicit-argument methods returning one scalar. Require a non-nil receiver with stable contents for the duration of the call. The initial theorem covers this domain only. Expose it in scan, explain, the generated contract scaffold, check and verification evidence. Refuse verification if the boundary cannot be recorded and audited. Keep pointer and value receiver identities distinct in the IR and receipt digest. A change of receiver kind must invalidate old evidence.

In [discovery](../../../internal/core/discover.go) and [lowering](../../../internal/core/load.go), share receiver eligibility checks. Inspect all SSA uses of the receiver and derived addresses before representing it as a record value. Accept direct field loads and, in the composition stage, calls to proven read-only callees on the identical receiver. Check the entire reachable graph, including unused call results. Memoize completed analyses and reject cycles. The existing [local address analysis](../../../internal/core/records.go) permits stores. Reusing it unmodified would be unsound. Keep the writable borrow path separate.

Reject stores, escaping addresses, other pointer parameters, identity or nil tests, pointer phis, indirect calls, interface conversion, unsafe operations and unknown effects. Give the offending source site and, for transitive failures, the caller and callee. Reject unsupported code even when a user writes a restrictive contract. Defer nil-aware methods and general heap semantics.

### Add uint16 without widening the arithmetic surface

Resolve uint16 and named equivalents through the same width rules in discovery, SSA, IR validation, record fields, constants, Go evaluation, [render planning](../../../internal/core/plan.go) and both Lean paths. Use BitVec 16 for new word fields, with inclusive domain 0 through 65535. Preserve existing field types and proof interfaces. Exercise literals 0, 1, 32767, 32768 and 65535. Reject malformed IR with −1, 65536, or mismatched operands.

First support projection, equality and inequality. Audit numeric type switches so recognizing a new width never silently admits unsupported shifts, arithmetic or conversions. Test a second fixture outside bbolt using renamed fields, named uint16 and a different field order. If a bitwise mutation fails eligibility, report that separately from a failed property proof.

### Compose through the existing typed call plan

Resolve static method edges to their declared Go identities. Pass the same record snapshot into callees without a synthetic write-back. Validate receiver type, result type and effects before emission. Preserve short-circuit order and phi selection. Keep the existing executable and quoted paths. Include callee changes in the root receipt and replay the whole graph. Prove the root against the four literal values so a consistent mistake in all helper definitions cannot redefine correctness.

## Execution and experiments

| Workstream | Deliverable | Decision or exit test |
|---|---|---|
| A. Freeze | Record pinned scans by qualified symbol, constructor receipts, native tests and independent contracts. Run the outstanding uninterrupted Milestone 6 gate before merging dependent work. | Distinguish source drift from new support. Keep the benchmark manifest, tests and proofs on a separate bbolt branch during implementation. |
| B. Receiver | Implement read-only eligibility, field loads and explicit domain evidence. Start with the two InBucket getters. | Can Vergo distinguish a field read from a write or escape and invalidate evidence when the receiver changes? |
| C. Width | Add uint16 and differential fixtures independently of pointer methods. | Do all four execution paths preserve unsigned values above 32767 on both architectures? |
| D. Integration | Combine B and C, prove four leaf predicates, then lower same-receiver calls and prove IsValidPage. | Does ordinary method composition work without target-specific code or hidden assumptions? |
| E. Challenge | A separate reviewer tests unsafe cases, equivalent edits, regressions, agreement and receipt freshness. | Determine whether failures occur in eligibility, translation or proof, and retain a concrete Go witness for each semantic regression. |

After A, B and C can proceed in parallel. Assign a single integration owner to shared type and plan files. Freeze the contracts before proof authoring. Have a fresh reviewer run from the installed CLI with only the module guide. Keep benchmark Go edits in disposable copies.

### Required challenges

1. Verify the constructor, getters, leaves and composed method. Reverse the order of two classifiers and replay the same contracts and proofs. Record any proof maintenance separately.
2. Replace branch equality with equality to 0x03, then separately omit the freelist case. Both edits use supported operations and must translate, invalidate evidence and fail the affected proofs. Check 0x01, 0x03 and 0x10 natively. An unchanged caller must lose freshness when only its callee changes.
3. Test a hidden setter in a called helper, a returned field address, nil-sensitive control flow and an unsafe conversion. Each must fail closed before proving. Confirm that existing setters and Page.Meta remain blocked.
4. Compare native Go, IR evaluation, executable Lean and interpreted Lean on the boundary set, every one-hot value, mixed flags, randomized headers and field permutations. Exhaust all flags natively on both widths. Batch probes to avoid one Lean process per value. Corrupt one quoted constant and require agreement failure. Corrupt both translations identically and require the independent oracle to detect it.

## Completion criteria

Run the following with a fresh binary, a pinned benchmark checkout and the reviewed two-platform manifest. Keep generated evidence out of source control.

```sh
# Vergo checkout
sh scripts/verify.sh
go install ./cmd/vergo
python -B research/m6/compare.py "$(go env GOPATH)/bin/vergo"
python -B research/m3/replay.py

# bbolt checkout, with the installed binary on PATH
for arch in amd64 386; do
  GOOS=linux GOARCH="$arch" vergo scan --json ./... > "/tmp/bbolt-$arch.json"
  GOOS=linux GOARCH="$arch" go test -count=1 ./internal/common
done
vergo verify --json
vergo status
```

Require one uninterrupted Vergo gate, preservation of all 44 standard-library targets, 64 frozen pre-M6 model digests, the signed matrix, four self-checks and 24 historical sessions with their edits. Record wall time, peak memory, scan deltas, proof edits and diagnostic locations. Publish a replay guide pinned to both commits. Report acquisition of new candidates separately from proved properties. No general pointers, writable receiver methods, byte reinterpretation, mmap, database workloads or concurrency proofs enter this milestone.
