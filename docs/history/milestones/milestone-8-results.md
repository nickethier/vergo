# Milestone 8 results — bbolt header updates
Historical, not current behavior.

[Plan](milestone-8.md) · [Replay](../research/m8/README.md) · [Writable methods](../../modules.md#writable-pointer-methods) · [bbolt contracts](https://github.com/nickethier/bbolt/tree/df21293a368e900f0b81c0774791535510561da8/verify)

For every bucket header, `InBucket.IncSequence` advances the counter modulo 2^64 and preserves the root. At the maximum sequence it wraps to zero. A deliberately broken version incremented the sequence correctly and also cleared the root. Starting at root 7 and sequence 0, Go produced root 0 and sequence 1. The whole-record property detected that second store.

## What changed

Vergo now lowers direct stores to an exclusively accessed, non-nil receiver on a flat scalar record. A Go method with no result becomes a function from the starting snapshot and optional scalar argument to the final snapshot. Loads keep the value they observed even when a later store changes the same field. [Validation](../../../internal/core/receiver_writes.go) reconstructs the final fields from the ordered store log and checks their types and ownership. The CLI records the caller assumption in the proof interface and evidence.

The caller is responsible for exclusive access. Extraction of the stores and resolution of earlier loads remain trusted. These proofs concern generated header models. They do not cover arbitrary callers, mapped memory, transactions or recovery.

## Coverage

[Vergo d3c0e29](https://github.com/nickethier/vergo/tree/d3c0e29d63907a4c45c7bc07bc8e02e7441e8ce5) and [bbolt df21293](https://github.com/nickethier/bbolt/tree/df21293a368e900f0b81c0774791535510561da8) identify the tested implementation and benchmark files. Both scans loaded 14 packages and found exactly 34 candidates among 561 declarations. The 527 remaining declarations include the public database API. All gains were in internal/common. Production Go files and module dependencies were unchanged.

| Group | Targets | Passing checks across Linux amd64 and 386 |
|---|---:|---:|
| Prior constructor, classifiers and getters | 20 | 40 |
| Bucket setters and sequence increment | 3 | 6 |
| Page setters | 4 | 8 |
| Branch element setters | 3 | 6 |
| Leaf element setters | 4 | 8 |
| Total | 34 | 68 |

The manifest replay took 213 seconds with a largest child RSS of 544 MiB. All 68 checks showed translation agreement, a proved property and fresh evidence. Each width had an exact match between candidate and proved selector sets. All 40 prior Model module digests matched the [M7 pins](../../../research/m8/m7-models.json). Native tests passed on both widths and vet passed for internal/common.

## What the readers observe

The [three corollaries](../../../research/m8/composition.lean) passed on each width in a separate 25-second replay. They use nine generated models and their reviewed proofs. The replay checks fresh evidence, shares identical record declarations, isolates method definitions and audits the resulting theorems for unapproved axioms.

- Set a sequence, increment it and read both fields. The result is the wrapped successor and the original root.
- Set page flags, then change the count. The page classifier accepts exactly 1, 2, 4 and 16 regardless of count.
- Set leaf flags, then test the bucket marker. Bit zero determines the result. A flag of 3 marks a bucket entry and fails the page validity check.

These six checks are separate from the manifest. In a disposable copy we changed only RootPage to return the stored root plus one. The receipts became stale and both original getter proofs failed. We then revised the getter contract to permit the wrong answer. All nine individual proofs passed on both widths. The unchanged bucket theorem still failed at the getter application.

## Attempts to break the result

The [update challenge](../../../research/m8/challenge.py) replayed the equivalent addition unchanged. Incrementing by two, clearing the root and assigning flags to count each produced a native failure, stale receipts and a failed property after independent validation of the altered translation. The M7 challenge also replayed the reordered classifiers, two faulty classifiers and unsupported pointer uses.

The [native comparison](../../../internal/core/update_oracle_test.go) exercised two field orders, 52 starting records, two methods and two architectures. All 416 complete post-states agreed across native Go, IR evaluation, executable Lean and interpreted Lean. Swapping two same-width fields in only the quoted translation broke agreement. Swapping both translations identically preserved agreement and failed the native comparison. Separate bbolt tests exhausted 65,536 page flags on each width.

## Regression evidence

Go 1.26.12 and Lean 4.22.0 ran with GOMAXPROCS=3 and emulated Linux 386. Times include concurrent jobs and are wall-clock observations. The historical comparison matched all 64 frozen model digests. All 24 historical sessions replayed with their edits. The new benchmark proofs use record equality and reflexivity after unfolding the contract. The M7 proofs needed no edits.

The full uncached `sh scripts/verify.sh` run passed uninterrupted in 35 minutes 27 seconds with a largest child RSS of 1,068 MiB. It covered module verification, vet, four self-checks, the 44 standard-library targets, the signed matrix and the receiver tests. The gate ran on a clean source archive of the implementation. The separately exercised benchmark scripts and results documentation were added afterward.
