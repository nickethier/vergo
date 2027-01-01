# Milestone 9 — Verify bbolt metadata updates
Historical, not current behavior.

**Original plan** · [Results](milestone-9-results.md) · [Roadmap](../../roadmap.md) · [M8 results](milestone-8-results.md) · [Native witnesses](../../../research/m9/meta_test.go.txt)

Does updating the root bucket change whether bbolt considers the freelist persisted? Prove that it cannot, even at the boundary where every bit of the freelist page ID is set. Bring the nested bucket header into the same whole-record proofs used for flat headers in M8.

## Behavior to prove

The [metadata predicate](https://github.com/nickethier/bbolt/blob/df21293a368e900f0b81c0774791535510561da8/internal/common/meta.go#L115) returns false exactly for [0xffffffffffffffff](https://github.com/nickethier/bbolt/blob/df21293a368e900f0b81c0774791535510561da8/internal/common/types.go#L18). Zero returns true. Freeze the literal independently of the Go constant. This is a decision about a field. It cannot establish that a page exists, contains a valid freelist or reached disk. The [commit path](https://github.com/nickethier/bbolt/blob/df21293a368e900f0b81c0774791535510561da8/tx.go#L215) writes the sentinel when syncing is disabled. That caller remains outside the proof.

Prove three additional properties per architecture from the checked models. Count them separately from function coverage.

1. SetFreelist(f) followed by Freelist and IsFreelistPersisted yields f and the exact sentinel decision. Replacing the root afterward preserves both observations.
2. SetRootBucket(NewInBucket(r, s)) replaces both nested fields and preserves every other field. Show that setting the root and setting the freelist commute. Include inline root zero. Read the stored root by model projection, without claiming that the pointer-returning RootBucket is verified.
3. IncTxid and DecTxid are inverses in both orders on the entire record. Separately prove the exact successor and predecessor modulo 2^64. Two no-ops would also satisfy the inverse property. Check the Txid getter after each operation.

## Baseline and coverage targets

Pin [Vergo 00c29f8](https://github.com/nickethier/vergo/tree/00c29f8c08d10556e10a3d36bcc19995532f85ab) and [bbolt df21293](https://github.com/nickethier/bbolt/tree/df21293a368e900f0b81c0774791535510561da8). Go 1.26.12 scans on linux/amd64 and linux/386 each loaded 14 packages, with 34 candidates and 527 blocked declarations. Of 309 receiver blockers, 26 are on Meta. Twenty-two stop at the nested InBucket field and four stop at the argument check. Six methods have additional effects outside this milestone.

| Stage | Required Meta selectors | Added | Total targets | Two-width checks |
|---|---|---:|---:|---:|
| Preserve M8 | Existing bbolt manifest | 0 | 34 | 68 |
| Snapshot | Magic, Version, PageSize, Flags, Freelist, Pgid, Txid, Checksum, IsFreelistPersisted | 9 | 43 | 86 |
| Scalar updates | SetMagic, SetVersion, SetPageSize, SetFlags, SetFreelist, SetPgid, SetTxid, SetChecksum | 8 | 51 | 102 |
| Transaction arithmetic | IncTxid, DecTxid | 2 | 53 | 106 |
| By-value replacement | SetRootBucket | 1 | 54 | 108 |

These are release targets. The stages describe proof order. General rules may expose several groups at once. Require all 54 named functions on each width, report extras separately, and leave production Go, go.mod and go.sum untouched.

## Implementation sequence

1. **Nested snapshots.** Start with IsFreelistPersisted. Reuse the [record schema](../../../internal/core/records.go) and existing depth and size bounds. Replace the flat-field checks in [receiver analysis](../../../internal/core/readonly.go) and [IR validation](../../../internal/core/receiver_boundary.go) with matching recursive eligibility checks. Admit named, non-generic value records with supported scalar leaves. Reject references anywhere in the tree, including unused fields. Preserve record identity, declaration order, widths and the stable, non-nil receiver assumption. A nested field can travel intact even when a method only reads an outer field.
2. **Preservation under writes.** Extend [store validation](../../../internal/core/receiver_writes.go) to carry the untouched root through each scalar update. Require exact equality of the post-state to the pre-state with one field replaced. Keep exclusive access explicit. Test the transaction counter at zero, one, maximum minus one and maximum. Reuse unsigned 64-bit operations on the named Txid type.
3. **Whole-field replacement.** Permit a by-value record argument whose identity matches the destination field. Follow actual Go SSA for SetRootBucket. Support a direct store of the complete argument. Reject a same-layout foreign type, width mismatch, escaped address or store through another pointer. Keep general nested pointer traversal out of scope. Test changing the caller’s local input after assignment.
4. **Evidence and composition.** Keep discovery, authoring, evaluation, both Lean translations and receipts consistent. Bind the full nested schema and store sequence. Freeze contracts before proof work. Extend the [composition replay](../../../research/m8/compose.py) to share multiple checked record definitions in dependency order. Its current single-structure split cannot safely merge standalone InBucket with Meta containing InBucket. Reject conflicting definitions. Audit fresh proofs and exercise stale dependencies by changing only a getter.

Keep Meta.RootBucket, Copy, Write, Validate, Sum64 and Print blocked. They require escaping addresses, multiple pointers, page mutation, errors, unsafe hashing or I/O. Keep BucketStats.Add as a follow-up public API pilot. Its conditional depth maximum and signed machine-width additions need separate rules.

## Native baseline and negative controls

From Vergo run `sh research/m9/baseline.sh ../bbolt` with both Linux widths executable. The script archives the pinned fork into a temporary directory. On both widths the original passed and each of three edits failed at the expected native witness. These are native observations only.

| Edit | Distinguishing observation |
|---|---|
| Use zero as the sentinel | Freelist zero must be classified as persisted |
| Increment by two | Starting from zero must yield one |
| Also clear checksum in SetRootBucket | Replacing the root must retain checksum 23 |

During implementation repeat all three with frozen proof inputs. Require stale receipts, independent translation agreement and failure of the affected original property. Replay an equivalent negated equality unchanged. Compare native Go, IR, executable Lean and interpreted Lean on complete records with unequal sentinels, boundary values, randomized data and reordered layouts. Swap two same-width fields in the quoted translation alone, then in both translations. The first must break agreement and the second must fail native comparison.

## Release gate

- Run the full [M8 regression sequence](../research/m8/README.md) against its pinned checkout. Keep its fixed 68-check matrix separate from the expanded manifest. Preserve its six composition checks and compare all 68 prior model hashes. Investigate any drift.
- On the expanded fork, run both scans and native internal/common tests, vet, verify and status. Match selectors by package and platform. Require 108 fresh successful checks plus six new composition checks. Replay the negative controls and report precise unsupported-operation diagnostics.
- Publish the pinned replay, timing, peak memory, proof changes and remaining limitations. Require an uninterrupted `sh scripts/verify.sh`, 44 standard-library targets, four self-checks, the signed matrix, 64 frozen model hashes and the 24 historical sessions with edits.
