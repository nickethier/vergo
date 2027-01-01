# Milestone 7 results — bbolt page headers
Historical, not current behavior.

[Plan](milestone-7.md) · [Baseline](../early/bbolt-pilot.md) · [bbolt proofs](https://github.com/nickethier/bbolt/tree/4a91bbc2d4c461209cc7cef5ad18f38bf3bc797e/verify) · [Reproduce](../research/m7/README.md) · [Method eligibility](../../modules.md#read-only-pointer-methods)

The model of [Page.IsValidPage](https://github.com/nickethier/bbolt/blob/dd14c152b0da15b6d1568e146295dfdd57906cff/internal/common/page.go#L78) accepts exactly **0x01, 0x02, 0x04 and 0x10**, for every page ID, count and overflow. A mixed flag such as 0x03 fails. A separate proof checks that leaf entries use a different rule. Their bucket marker is the low bit, so 0x03 does mark a bucket entry.

The pointer claims assume a non-nil receiver with stable contents throughout the call. The proofs cover generated models of header decisions and field access. They do not establish mapped-memory safety, page integrity or database recovery.

## Coverage

Vergo b371369 and the [new implementation](https://github.com/nickethier/vergo/tree/002456b9b323dcffb708b7537a5caa4dadf822f7) scanned [bbolt dd14c15](https://github.com/nickethier/bbolt/tree/dd14c152b0da15b6d1568e146295dfdd57906cff) with Go 1.26.12 and Lean 4.22.0 on Linux amd64 and emulated Linux 386. Each loaded 14 packages without errors. Per architecture, 1 of 561 declarations rendered before and 20 after. All gains were in internal/common. Of 541 remaining blockers, 329 concern receivers. The public root API still has no candidates.

| Targets | Functions | Passing platform checks |
|---|---:|---:|
| Constructor, two bucket getters, four page classifiers and their composition | 8 | 16 |
| Page ID, flags, count and overflow getters | 4 | 8 |
| Branch and leaf element accessors including IsBucketEntry | 8 | 16 |
| Total | 20 | 40 |

The original 12 contracts and manifest were frozen before proof authoring. Eight additional contracts were frozen separately. The combined run took 192 seconds with GOMAXPROCS=2 and a largest child RSS of 554 MiB during concurrent testing. All 40 receipts were fresh. The proved selectors matched the candidate sets on both widths. Each method report carried the receiver assumption. Both constructor models retained their baseline digests. Native tests passed on both widths and vet passed for internal/common. Production Go files, go.mod and go.sum were unchanged.

## Implementation

[Receiver analysis](../../../internal/core/readonly.go) checks the static method graph before erasing addresses. The [IR validator](../../../internal/core/receiver_boundary.go) checks the named record, scalar fields and result. Each callee must take the identical snapshot. A receiver marker distinguishes pointer and value methods in serialized IR, authoring and evidence. The checker rejects missing or inconsistent domain metadata. [Width handling](../../../internal/core/integer.go) admits uint16 and named equivalents as BitVec 16 for projection and equality. Existing uint32 bit operations suffice for leaf entries.

## Attempts to break the result

The [challenge](../../../research/m7/challenge.py) took 275 seconds on the expanded benchmark. It fixed the manifest and proof inputs across disposable copies. An identical copy retained fresh evidence. Both platforms agreed on these outcomes.

| Edit | Native witness | Verification outcome |
|---|---|---|
| Reorder branch and meta checks | Same accepted set across 65,536 flags | All 24 scoped checks passed unchanged |
| Change only IsBranchPage to recognize 0x03 | 0x03 became valid and 0x01 invalid | Both the changed method and unchanged caller became stale. Translation validated and all four affected proofs failed |
| Remove the freelist check | 0x10 became invalid | Translation validated and both caller proofs failed |
| Hide a store behind a call, return a field address, inspect nil or use unsafe | Unsupported pointer behavior | Source-located blockers on both widths |

Proof drafts using `bv_decide` introduced `Lean.ofReduceBool`, which the audit rejected. Symbolic case analysis and a bit-vector lemma passed the existing audit.

The [independent oracle](../../../internal/core/page_oracle_test.go) exhausted the flag space natively for two differently ordered records. For 117 sampled headers per layout it compared seven methods across Go, IR evaluation, executable Lean and interpreted Lean. Corrupting a quoted literal broke agreement. Corrupting both translations identically preserved agreement but failed the native witness. Shared rendering and extraction remain inside the [trust boundary](../merged/consolidation.md).

## Regression evidence

All 64 frozen pre-Milestone 6 model files were byte-identical. All 24 historical sessions and their edits replayed. All 19 scan candidates in the pinned Vergo checkout survived on each architecture. The Go suite also passed with Lean absent.

The complete uncached `sh scripts/verify.sh` passed uninterrupted in 37 minutes 9 seconds, including vet, four Vergo self-checks, the 44 standard-library entry points, and the new receiver, width and differential tests. The [baseline run](milestone-6-results.md) also passed uninterrupted. Both ran from clean source snapshots with GOMAXPROCS=3. Timings include concurrent jobs.
