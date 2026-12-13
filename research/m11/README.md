# Replay the composition baseline

[Milestone 11](../../docs/milestone-11.md) starts with the [12 probes](../../testdata/composition/probes.go) from 86b5db5 and the Vergo compiler from 54d050c. On linux/386 and linux/amd64, Count and Zero render and ten declarations are blocked. [baseline.json](baseline.json) records the fixture digest, common first blockers and platform-specific Model and rendering evidence hashes. The latter bind the interface, assumptions, IR and Model. [Count](Count.lean) and [Zero](Zero.lean) supply the contracts required by the obligations command. This comparison measures discovery and rendering only. It never counts a proof.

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

Both modes fail on fixture or inventory drift, loss of a historical candidate, or a changed Model or interface hash. Historical mode also requires exact blockers. Current mode reports new candidates and changed blockers separately. A changed first blocker alone gives no evidence of successful translation.

## Implementation inventory at 54d050c

| Area | Restriction to revisit | Invariant to preserve |
|---|---|---|
| [Lowering](../../internal/core/load.go) | Primitive and operator allowlists block Narrow, Word, Pair, Sum, Mask and Split. The writable result list misses Inc. | Use Go's checked operand types, target sizes and actual SSA stores. |
| [Validation](../../internal/core/validate.go) | Writable parameters after the window must be int. Result tuples follow a fixed list. [Direct stores](../../internal/core/direct_stores.go) reject Flip's computed value. | Check operand domains, result order, one exclusive window, current memory versions and failure ordering, including after deserialization. |
| [Effects](../../internal/core/effects.go) | Some adapters reject signed division and unbounded shift counts. | Preserve dominating checks, including for unused results. Handle minimum signed value divided by −1 and negative shift counts explicitly. |
| [Layout](../../internal/core/interface.go) | The read adapter restricts results to int or bool, blocking At and Read. | Keep explicit results distinct from post-state. Preserve the difference between an invalid access and a successful false result. |

Update the rejection cases in [signed frontend](../../internal/core/signed_frontend_test.go), [signed division](../../internal/core/signed_render_test.go), [uint16](../../internal/core/uint16_test.go) and [scan](../../cmd/vergo/scan_test.go) as operations gain coverage. Replace each newly legal case with a positive boundary test. Keep malformed constants, mismatched operands, [late faults and corrupted store histories](../../internal/core/named_slice_test.go) as negative controls.

## Prove the first four contracts

Run `python3 -B research/m11/replay.py "$trial/current"` with the binary built above and Lean 4.22.0 on PATH. The script copies the unchanged probe package into a temporary module with its own manifest. It checks Count, Zero, At and Read, then requests fresh status on both widths. The root self-check manifest stays unchanged.

At must return no result on an out-of-bounds read. Read guards its load and must return a successful pair containing zero and false for the same index. A missing result cannot satisfy that contract. The slice contents must remain stable during reads and the caller must lend the window exclusively to Zero.
