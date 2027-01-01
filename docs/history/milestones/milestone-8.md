# Milestone 8 — Prove bbolt header updates
Historical, not current behavior.

**Original plan** · [Results](milestone-8-results.md) · [Roadmap](../../roadmap.md) · [Milestone 7 results](milestone-7-results.md) · [Module workflow](../../modules.md)

Can a maintainer change how bbolt advances a bucket sequence and know if the change also corrupts the root page? Prove the complete state after each update. Start with [InBucket.IncSequence](https://github.com/nickethier/bbolt/blob/4a91bbc2d4c461209cc7cef5ad18f38bf3bc797e/internal/common/bucket.go). For every starting header, including an inline bucket with root zero, require

```text
after.sequence = (before.sequence + 1) mod 2^64
after.root     = before.root
```

At the maximum sequence the next value is zero. Strict growth holds only below that maximum. A proof that checks just the counter would miss a second store that clears the root. The public Bucket.NextSequence also checks transaction state and may materialize a node. Its full behavior remains outside this claim.

## Coverage budget

Pin [Vergo a287736](https://github.com/nickethier/vergo/tree/a287736d086fb0db462b1050127030bddb5529eb) and [bbolt 4a91bbc](https://github.com/nickethier/bbolt/tree/4a91bbc2d4c461209cc7cef5ad18f38bf3bc797e), Go 1.26.12 and Lean 4.22.0. Fresh scans on linux/amd64 and linux/386 each loaded 14 packages and found 20 candidates among 561 declarations. All 14 additions below are blocked on both platforms. They use the same four flat records as the existing proofs.

| Stage in internal/common | Required selectors by receiver | Added | Cumulative targets | Checks on two widths |
|---|---|---:|---:|---:|
| Retain the M7 manifest | Constructor, getters and classifiers | 0 | 20 | 40 |
| InBucket | SetRootPage, SetInSequence, IncSequence | 3 | 23 | 46 |
| [Page](https://github.com/nickethier/bbolt/blob/4a91bbc2d4c461209cc7cef5ad18f38bf3bc797e/internal/common/page.go) | SetId, SetFlags, SetCount, SetOverflow | 4 | 27 | 54 |
| branchPageElement | SetPos, SetKsize, SetPgid | 3 | 30 | 60 |
| leafPageElement | SetFlags, SetPos, SetKsize, SetVsize | 4 | 34 | 68 |

For each setter prove equality of the entire output to the input record with exactly the selected field replaced by the supplied value. Quantify over every field and input bit, including equal old and new values. Freeze the independent contracts before writing proofs. Use the shipping Go methods without wrappers, source rewrites or package-specific lowering.

## Bring the read and write proofs together

Require three corollaries using the generated models and reviewed M7 results. Count them separately from Go targets. Bind each replay to all participating models and proofs, using isolated Lean namespaces to avoid collisions. If the CLI cannot express a cross-target dependency, ship a reproducible Lean replay alongside the manifest and run it in the gate.

- After SetInSequence(s) followed by IncSequence, InSequence reads the wrapped successor and RootPage reads the original root.
- After Page.SetFlags(f), IsValidPage holds exactly for 1, 2, 4 and 16. SetCount preserves that verdict for every count.
- After leafPageElement.SetFlags(f), IsBucketEntry reads the low bit. Use 3 to distinguish the leaf rule from the page rule.

These compose model results. They add no claim about translating an arbitrary Go caller.

## Implementation order

1. **Define the boundary.** Keep [read-only analysis](../../../internal/core/readonly.go) intact. Introduce a distinct receiver effect for straight-line methods on a named flat scalar record with zero or one scalar argument and no Go results. Require a non-nil receiver with exclusive access during the call. Surface that caller assumption in authoring, diagnostics and receipts. The checker can constrain the method body, while the caller owns exclusivity.
2. **Track every store.** Resolve direct receiver field addresses before erasing them. Lower loads against the current record version and stores to successive immutable values in source order. Support repeated stores, reads after writes and multiple fields so a stray store reaches the property checker. Keep pre-store SSA values bound to their original version. Return the final snapshot as the model outcome. Preserve named Pgid and unsigned widths without widening the sequence increment.
3. **Validate and render.** Extend the [IR boundary](../../../internal/core/receiver_boundary.go), evaluator, [typed plan](../../../internal/core/plan.go), executable Lean and quoted interpreter together. Validate receiver identity, field ownership, widths, version flow and final output independently on deserialization. Reject an omitted effect or a write labeled read-only. Keep writable slices and read-only models unchanged. Include the effect, domain and update sequence in evidence identity.
4. **Pilot and expand.** Take the three bucket methods through scan, explain, authoring, verify and status first. Freeze the frontend, then try page and element methods. Log any additional compiler change and rerun earlier stages. Keep benchmark changes to the manifest, proofs, tests and replay material. Preserve production Go and module files byte for byte.

Reject nil tests, escapes, pointer arguments, indirect writes, unmodeled calls, unsafe access and nested records with source locations. Retain the M7 rejection of a write hidden in a read-only call graph. Defer Meta, mapped bytes, freelists, concurrency, durability and public API verification.

## Attempts to falsify the proofs

| Change in a disposable checkout | Required observation |
|---|---|
| Replace sequence++ with sequence = sequence + 1 | Same contracts and proofs replay on both widths |
| Increment by two | Starting at zero yields two instead of one |
| Increment correctly and also clear root | Starting at root 7 and sequence 0 yields sequence 1 but violates preservation |
| Store SetFlags into count | From flags 1 and count 9, input 3 leaves flags 1 and changes count to 3 |
| Change only a getter used by a corollary | Rebuild its dependent theorem and detect the wrong observation |
| Swap two same-width fields in quoted output only | Translation agreement fails |
| Swap them identically in both translations | Independent native comparison detects the shared defect |

For supported faulty Go edits require stale evidence before replay, successful translation checks and a failed original property. Confirm witnesses in native Go. Record unsupported code, timeouts and proof failures separately. A failed tactic alone supplies no counterexample.

Compare native Go, IR evaluation, executable Lean and interpreted Lean on complete post-states. Include zero, one, maxima, near-wrap inputs, unequal field sentinels, randomized records and a reordered synthetic layout. Exhaust uint16 flags natively on each width. Add synthetic tests for a load between stores, an old value reused after a write and two writes to one field.

## Release gate

Run from clean checkouts. Use the [M7 replay](../research/m7/README.md) for the original benchmark and challenges. For the expanded bbolt checkout run the following with a freshly built Vergo on PATH.

```sh
set -eu
out=$(mktemp -d)
for arch in amd64 386; do
  GOOS=linux GOARCH="$arch" vergo scan --json ./... > "$out/scan-$arch.json"
  GOOS=linux GOARCH="$arch" go test -count=1 ./internal/common
done
go vet ./internal/common
vergo verify --json > "$out/verify.json"
vergo status --json > "$out/status.json"
```

Require all 34 named targets on each architecture, 68 fresh successful checks and all three corollaries on each width. Compare selector sets by package and platform. List any extra candidates separately. Publish before/after scans, replay instructions, pinned commits, proof maintenance, timings and peak memory. Keep generated receipts out of Git.

Run an uninterrupted `sh scripts/verify.sh` in Vergo. Retain 44 standard-library targets, four self-checks, the signed matrix, 64 frozen model digests and 24 historical sessions with edits via the [M6 comparison](../../../research/m6/compare.py) and [M3 replay](../../../research/m3/replay.py). Recheck the M7 read-only models for drift and explain any digest change.
