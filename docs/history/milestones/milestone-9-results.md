# Milestone 9 results — bbolt metadata
Historical, not current behavior.

[Plan](milestone-9.md) · [Replay](../research/m9/README.md) · [Proofs](https://github.com/nickethier/bbolt/tree/c33682e3617ffeebc908dbb135c05e7168a14f34/verify) · [Receiver assumptions](../../modules.md#writable-pointer-methods)

Replacing the root bucket preserves both the freelist page ID and the answer to `Meta.IsFreelistPersisted`. The only ID that returns false is `0xffffffffffffffff`. Zero returns true. This proves how the model interprets a metadata field. Whether that page exists or survived a crash requires separate evidence.

## Coverage and scope

The [Vergo implementation](https://github.com/nickethier/vergo/tree/3b5d230fbb58082ec3dada55129f8d4c3170b7b6) and [bbolt benchmark](https://github.com/nickethier/bbolt/tree/c33682e3617ffeebc908dbb135c05e7168a14f34) use Go 1.26.12 and Lean 4.22.0. Each Linux width loaded 14 packages and found 54 candidates among 561 declarations. The manifest matched the candidate set exactly. All 108 checks had translation agreement, a proved property and fresh evidence. All 68 prior Model module hashes matched the [M8 pins](../../../research/m9/m8-models.json). No bbolt production Go or dependency files changed.

| Methods | Targets | Checks on amd64 and 386 |
|---|---:|---:|
| Prior bucket, page and element proofs | 34 | 68 |
| Meta getters and freelist decision | 9 | 18 |
| Meta scalar setters | 8 | 16 |
| IncTxid and DecTxid | 2 | 4 |
| SetRootBucket | 1 | 2 |
| Total | 54 | 108 |

The [receiver analysis](../../../internal/core/readonly.go) checks all fields of nested named value records, including those unused by the method. The [write checker](../../../internal/core/receiver_writes.go) permits replacing an entire field with an argument of the matching named type. It rejects indirect writes. Read-only methods require non-nil, stable receivers. Writes require non-nil receivers with exclusive access. The caller must supply those conditions. The mapping from Go loads and stores to snapshots remains trusted.

## What composition adds

The [metadata theorems](../../../research/m9/composition.lean) reuse eight checked methods. The replay compares nested schema definitions before sharing them. Reversing the two same-width bucket fields in one declaration caused rejection on each width.

- Setting the freelist and then replacing the root preserves the supplied ID and the exact sentinel decision.
- A root built with NewInBucket retains both inputs and replaces only the root. Updating the root and freelist in either order gives the same whole record.
- The transaction getter observes the successor or predecessor modulo 2^64. Increment and decrement in either order restore the entire metadata record.

Each theorem passed on both widths. The six earlier composition checks also replayed. These twelve checks are separate from the manifest and cover generated models, leaving transaction orchestration outside the claim.

In the [getter challenge](../../../research/m9/getter_challenge.py), Freelist returned the high-water page ID instead of the stored freelist ID. With freelist zero and high-water ID 17, the native test failed. Both receipts became stale. The altered translation validated but the original getter proof failed. In a disposable copy we revised only the getter contract to accept the incorrect observation. All eight individual methods then passed on both widths. The unchanged freelist theorem rejected the getter on both.

## Independent comparisons and mutations

The [native test](../../../testdata/pageoracle/metadata_test.go) and [translation test](../../../internal/core/metadata_oracle_test.go) checked two record layouts, 32 cases, two methods and two widths. All 256 complete post-states agreed across Go, IR evaluation, executable Lean and interpreted Lean. The cases include inline roots, unequal fields, randomized records and transaction ID wraparound. Swapping the root and reserve buckets only in the quoted program broke agreement. Swapping both translations preserved agreement and failed the native comparison.

The [source mutations](../../../research/m9/challenge.py) used fixed proof inputs. Rewriting inequality as negated equality passed. During development the initial reflexivity proof failed on that rewrite. Splitting on the all-ones sentinel made both forms replay. Each faulty change below produced a native witness on both widths, invalidated evidence, passed translation validation and failed the original property.

| Edit | Native witness |
|---|---|
| Use zero as the sentinel | ID zero was classified as absent |
| Increment by two | Transaction ID zero became two |
| Clear checksum while setting the root | The original checksum of 23 became zero |

## Remaining boundaries

Of the 507 blocked declarations, six are methods on [Meta](https://github.com/nickethier/bbolt/blob/c33682e3617ffeebc908dbb135c05e7168a14f34/internal/common/meta.go). These are the first blockers reported in the pinned checkout.

| Method and line | First blocker | Additional scope |
|---|---|---|
| Validate, 25 | Unsupported error result | Checksum computation |
| Copy, 37 | Pointer argument | Destination aliasing |
| Write, 42 | Pointer argument | Page writes, panic conditions and checksum |
| Sum64, 62 | External call to fnv.New64a | Unsafe access to layout-dependent bytes |
| RootBucket, 103 | Pointer result | Address of a nested field escapes |
| Print, 151 | Interface argument | I/O effects |

## Regression evidence

The expanded manifest took 390 seconds with a largest child RSS of 548 MiB. Native tests passed on both widths and vet passed for internal/common. The frozen comparison matched 64 model hashes. All 24 historical sessions and edits replayed successfully. Timings include concurrent jobs with GOMAXPROCS=3 and emulated Linux 386.

The pinned M8 manifest passed all 68 checks. Its composition and getter challenges passed, as did the M7 classifier and M8 update mutation suites. Scanning that earlier checkout exposed the 20 additional candidates expected from the new receiver support.

The uncached `sh scripts/verify.sh` gate passed uninterrupted in 37 minutes 9 seconds with a largest child RSS of 1,072 MiB. It included module verification, vet, four Vergo self-checks, 44 standard-library targets, the signed matrix and the native comparisons. The gate used a clean archive of the implementation. The separately exercised getter and schema challenges and this report were added afterward.
