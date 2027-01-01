# Replay the composition baseline
Historical, not current behavior.

[Milestone 11](../../milestones/milestone-11.md) starts with the [12 probes](../../../../testdata/composition/probes.go) from 86b5db5 and the Vergo compiler from 54d050c. On linux/386 and linux/amd64, Count and Zero render and ten declarations are blocked. [baseline.json](../../../../research/m11/baseline.json) records the fixture digest, common first blockers and platform-specific Model and rendering evidence hashes. The latter bind the interface, assumptions, IR and Model. [Count](../../../../research/m11/Count.lean) and [Zero](../../../../research/m11/Zero.lean) supply the contracts required by the obligations command. This comparison measures discovery and rendering only. It never counts a proof.

Run from the Vergo root with Go 1.26.12 and Python 3.9 or later. An archive keeps the historical compiler separate from the working tree containing the fixture.

```sh
set -eu
trial=$(mktemp -d)
git archive 54d050ce60bcb0c6c5fb71bf5d21987d4177223c | tar -xf - -C "$trial"
(cd "$trial" && go build -o "$trial/m10" ./cmd/vergo)
python3 -B research/m11/compare.py --historical "$trial/m10"
go build -o "$trial/current" ./cmd/vergo
python3 -B research/m11/compare.py "$trial/current"
```

Both modes fail on fixture or inventory drift, loss of a historical candidate, or a changed Model or interface hash. Historical mode also requires exact blockers. Current mode requires all twelve candidates and reports changed blockers. A changed first blocker alone gives no evidence of successful translation.

## Implementation inventory at 54d050c

| Area | Restriction to revisit | Invariant to preserve |
|---|---|---|
| [Lowering](../../../../internal/core/load.go) | Primitive and operator allowlists block Narrow, Word, Pair, Sum, Mask and Split. The writable result list misses Inc. | Use Go's checked operand types, target sizes and actual SSA stores. |
| [Validation](../../../../internal/core/validate.go) | Writable parameters after the window must be int. Result tuples follow a fixed list. [Direct stores](../../../../internal/core/direct_stores.go) reject Flip's computed value. | Check operand domains, result order, one exclusive window, current memory versions and failure ordering, including after deserialization. |
| [Effects](../../../../internal/core/effects.go) | Some adapters reject signed division and unbounded shift counts. | Preserve dominating checks, including for unused results. Handle minimum signed value divided by −1 and negative shift counts explicitly. |
| [Layout](../../../../internal/core/interface.go) | The read adapter restricts results to int or bool, blocking At and Read. | Keep explicit results distinct from post-state. Preserve the difference between an invalid access and a successful false result. |

Update the rejection cases in [signed frontend](../../../../internal/core/signed_frontend_test.go), [signed division](../../../../internal/core/signed_render_test.go), [uint16](../../../../internal/core/uint16_test.go) and [scan](../../../../cmd/vergo/scan_test.go) as operations gain coverage. Replace each newly legal case with a positive boundary test. Keep malformed constants, mismatched operands, [late faults and corrupted store histories](../../../../internal/core/named_slice_test.go) as negative controls.

## Replay contracts and cross-package reuse

Run `python3 -B research/m11/replay.py "$trial/current"` with the binary built above and Lean 4.22.0 on PATH. The script copies the original probe package into a temporary module, leaving the repository manifest untouched. It requires validated translation, proved properties and fresh receipts from both verify and status for every package, selector and platform.

| Checks | Scope |
|---|---|
| 24 | Twelve original probes on linux/386 and linux/amd64 |
| 4 | [Balances.Credit and Deposit](../../../../research/m11/testdata/ledger/ledger.go) on both targets using the exact [Inc contract](../../../../research/m11/Inc.lean) and [proof](../../../../research/m11/IncProof.lean) |

At panics on an invalid index. Read guards the same access and returns zero and false instead. Zero, Flip and Inc specify the visible length and every final element. Inc also returns the original value at the index. Credit uses a named receiver, while Deposit calls an imported arithmetic helper. Read-only windows must remain stable. Writable windows require exclusive access. A failed optional result carries no memory, so the [direct-store validator](../../../../internal/core/direct_stores.go) separately checks that no failing access follows a write.

The integer contracts use least nonnegative residues for narrowing, balanced residues for signed wraparound, and the target's unsigned width for uintptr. Split distinguishes a zero divisor from signed overflow. Mask removes the intersection of its inputs using XOR. Its proof checks each bit independently.

## Challenge the proofs

Run `python3 -B research/m11/challenge.py "$trial/current"`. Each edit starts from fresh receipts. A native Go witness must distinguish the edit, status must mark the old receipts stale, and the new IR must validate against its model before the frozen proof fails on both targets.

| Change | Native witness |
|---|---|
| Compare the index as unsigned | Read(nil, −1) must return zero and false |
| Allow an index equal to the length | Read(nil, 0) must return zero and false |
| Exchange quotient and remainder | Split(7, 3) must return (2, 1) |
| Return the updated cell | Inc([7], 0, 3) must return 7 and leave [10] |

Run `go test -count=1 -v ./internal/core -run '^Test(IntegerMatrix|SignedTranslationMutations)$'` with Lean available. The integer matrix checks 66 generated functions and 533 observations per architecture, including 16 panics. It covers all 121 ordered conversions and 11 rotating shift-type pairs. The native result is compared with the IR evaluator and each Lean translation. Corrupting both translations can preserve agreement, so the mutation tests also require a native witness.

## Regression gate

GitHub Actions runs three independent jobs. The regression job runs `scripts/verify.sh`. The composition job runs these probes and challenges, the 64 historical models and the 24 historical proof sessions. The bbolt job runs [the pinned benchmark](../../../../scripts/verify-bbolt.sh) with the [Pgids checks](../m10/README.md). A signed reinterpretation of Pgids.Less now translates and fails its unsigned ordering proof.

The proofs assume the selected Go target width and the documented input domains. They rely on the Go frontend and the correspondence between Go and the IR. The differential checks sample that correspondence. Direct writes require one leading, exclusively borrowed uint64 slice. Conditional writes, a second writable window and unchecked failures after a write remain blocked.

The integrated local replay used Go 1.26.12 and Lean 4.22.0. Verify and status both reported 24 fresh probe checks and four fresh reuse checks in 44.9 seconds combined. The largest child process used 557,904 KiB peak RSS. All four source edits produced the expected failure on both platforms. The full regression remains a separate CI requirement.
