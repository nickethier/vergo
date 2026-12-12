# Vergo + Quint • Prototype Findings and Architecture Recommendation

> Synthesizes Stage 0 (`fixtures/`) and Tracks [Q-A](tracks/qa-forward-mbt/report.md), [Q-B](tracks/qb-trace-validation/report.md), [Q-C](tracks/qc-synctest-hybrid/report.md), [Q-D](tracks/qd-lean-quint-layer/report.md), and [Q-E](tracks/qe-randomized-mbt/report.md) on Go 1.27.0, Lean 4.22.0, Quint 0.35.0 (Rust evaluator 0.8.0), and Apalache 0.62.4 (Zulu Java 21). See [ux-proposal.md](ux-proposal.md) for the proposed combined Lean + Quint UX.

## Decision

**Adopt a three-layer architecture with two complementary Go conformance runners—never one extractor and never a single conformance mode:**

1. **Layer 1 — Unbounded local kernels (existing Vergo / Lean 4):** Keep Lean for pure and locally mutable Go functions where arithmetic width, bounds, and mathematical conservation matter (`Move`, `slices.Sort`, quorum/ballot math).
2. **Layer 2 — Protocol & concurrency models (Quint + Apalache):** Model state machines, interleavings, retries, cancellation, and time/leases in Quint. Run **tiered checks**: fast Rust simulation + mandatory reachability (anti-vacuity) gates on every edit (~1 s), and Apalache bounded symbolic verification (~5–14 s) as a deliberate Tier-2 gate.
3. **Layer 3 — Two Go conformance runners (zero SUT edits):**
   - **Primary for deterministic state machines, timers, channels, and simulated networks:** **Forward MBT inside Go's `testing/synctest`** (merging Q-A's `itf/` + `mbt.Driver[S]` with Q-C's `synctest.Test` bubble). Unmodified `time.Now()` TTLs and blocked channel/select calls replay deterministically in **< 0.5 ms** with zero wall-clock sleeps.
   - **Primary for real goroutine races & future live/integration services:** **Reverse Trace Validation** (Q-B: atomic `[invoke, return]` interval recording + quiescent-cut segmentation + 25-line polymorphic Quint linearizability search). Catches non-blocking lock-gap races (`LockGapTOCTOU`) that serialized or quiescence-only replay cannot reach.

Do **not** try to extract Quint specs from Go SSA, and do **not** collapse Quint results into Vergo's `model_proved` status.

---

## Side-by-side matrix across the frozen corpus

All four tracks ran against the **unmodified** frozen Go fixtures (`C1`–`C3`, zero SUT edits).

| Target / Mutant | Q-A Forward MBT | Q-B Reverse Trace Val | Q-C `synctest` Hybrid | Q-D Layered Lean + Quint |
|---|---|---|---|---|
| **C1** `transfer` Clean | `passed_clean` | `passed_clean` | `passed_clean` (Go probe) | `proved_unbounded` (Lean) + `checked_bounded` (Apalache) |
| C1-M1 `LockGapTOCTOU` | `mutant_missed` (serial) | **`mutant_caught`** (real goroutines, GOMAXPROCS 1/2/8) | `mutant_missed` serial / `flaky` batched (241/256) | **`mutant_caught`** in Quint model (outside Lean `Move`) |
| C1-M2 `DoubleCommit` | **`mutant_caught`** (0.6 ms) | **`mutant_caught`** | *(out of scope)* | **`mutant_caught`** in Quint model + native repro |
| C1-M3 `OverflowKernel` | **`mutant_caught`** (reservation guard) | **`mutant_caught`** (reservation guard) | *(out of scope)* | **`mutant_caught`** by Lean refutation; **`mutant_missed`** by bounded Quint (`0..5`) |
| **C2** `workqueue` Clean | `passed_clean` | `passed_clean` | `passed_clean` | *(C1 only)* |
| C2-M1 `CancelLeak` | **`mutant_caught`** (101 ms probe) | **`mutant_caught`** (watchdog `pending` + pre-cancel) | **`mutant_caught`** (0.41 ms via `Wait()` snapshot) | — |
| C2-M2 `DropOnClose` | **`mutant_caught`** (0.6 ms) | **`mutant_caught`** (4/4 drain rounds) | **`mutant_caught`** (0.21 ms) | — |
| C2-M3 `DuplicateOnRetry` | **`mutant_caught`** (0.6 ms, full-buffer gate) | **`mutant_caught`** (14–21/32 rounds) | `mutant_missed` serial / **`mutant_caught`** overlap (0.22 ms) | — |
| **C3** `lease` Clean | `passed_clean` | `passed_clean` | `passed_clean` | — |
| C3-M1 `UnfencedWrite` | **`mutant_caught`** (0.66 ms) | **`mutant_caught`** (sequential); `flaky` racing-only (3–6/8) | **`mutant_caught`** (0.10 ms) | — |
| C3-M2 `ZombieRenew` | **`mutant_caught`** (15.7 ms real wait) | **`mutant_caught`** (~100 ms sleep) | **`mutant_caught`** (0.10 ms, 2 virtual sec) | — |
| C3-M3 `BlindRelease` | **`mutant_caught`** (0.51 ms) | **`mutant_caught`** | **`mutant_caught`** (0.09 ms) | — |
| **Stutter-only spec** | — | — | — | **`vacuous_spec`** (0/6 witnesses) |
| **Total suite time** | 8.97 s (`-race`) | 78.6 s (`-race`, 43 tests) | **3.41 s** (`-race`) | 27.8 s (Lean + Rust + Apalache) |

---

## Five empirical lessons that change the design

1. **Lean and Quint catch strictly disjoint bug classes.**
   In Q-D, Apalache exhaustively checked all 216 `(A, B, n) ∈ (0..5)^3` inputs and **missed `MoveWrap`'s `uint64` overflow**, while Vergo's Lean proof caught it in 2.5 s across all `2^64` inputs. Conversely, Lean's `Move` proof passed unchanged on `LockGapTOCTOU` and `DoubleCommit`, which Quint refuted in 0.6 s. Both layers are necessary; neither substitutes for the other.

2. **`testing/synctest` collapses Q-A and Q-C into one superior Forward MBT runner.**
   Plain Forward MBT (Q-A) had to wait out real wall-clock deadlines on C3 (`15.7 ms`) and use 100 ms probes on C2 (`CancelLeak`). Inside `testing/synctest` (Q-C), unmodified `time.Now()` leases advanced 2 virtual seconds in **< 0.3 ms**, and `synctest.Wait()` exposed stuck canceled submits via snapshot comparison in **0.41 ms**—with zero edits to the Go SUT. The only catch: `synctest.Wait()` only observes *durable blocking* (`chan`, `select`, `time.Sleep`); it cannot pause inside a non-blocking mutex gap (`runtime.Gosched()`).

3. **Reverse Trace Validation catches non-blocking races—but has sharp engineering traps.**
   Q-B caught all 9/9 mutants on unmodified Go with real goroutines, using just 25 lines of polymorphic Quint (`engine.qnt`). Four concrete lessons emerged:
   - **Quint 0.35 typecheck cliff:** One large trace list literal made `quint typecheck` superlinear (32 s for 484 ops; >72 s / timeout for 964 ops). Splitting traces at quiescent points into small `pure val` segments cut 484 ops from **32 s → 4 s** (8× faster).
   - **Combinatorial blowup:** `n` mutually overlapping commuting ops grows as `2^n` (`n=12` took 5.5 s). Production trace validation must cut at quiescence and bound overlap (or sample/POR).
   - **Spec granularity & racing-only blind spots:** Calls spanning multiple atomic steps (`Close` = `CloseBegin` + `CloseDone`) cause false alarms if modeled atomically; and racing-only pairs (`Write(old) ‖ Write(cur)`) can hide fencing bugs when "both accepted" is legal under one order—always include sequential "late" probes.
   - **Watchdogs & `-race` interaction:** Hanging liveness bugs (`CancelLeak`) deadlock a naive harness without a watchdog emitting a `pending` event; and atomic recorder stamps add happens-before edges that can mask SUT data races from Go's `-race` detector (keep an uninstrumented `-race` test alongside trace validation).

4. **Anti-vacuity and campaign-level scenario coverage are mandatory.**
   - Q-D proved a stutter-only spec passes both `quint run` and Apalache safety checks with zero errors, while reachability gating catches it immediately (`vacuous_spec`).
   - Q-E resolved Quint 0.35's `--witnesses` deprecation: `--witnesses` is deprecated, fail-open (exit 0), and omits counts from `--out` JSON. The replacement is `observation` definitions + `quint run --observation NAME --out FILE`, which returns machine-readable `(exit=0, status:"observed")` vs `(exit=1, status:"not observed")`. **Two caveats:** multiple `--observation` flags succeed if *any* is reached (so each goal needs its own run), and `--observation` is boolean-only.
   - **Critical MBT finding (Q-E):** Pure uniform `any { ... }` randomized MBT (50 traces × 30 steps in `synctest`) caught all 3 C3 lease mutants cleanly (27–48/50 traces, replay in **6–15 ms total**!) and C1 `DoubleCommit` (30–35/50), **but missed C2 `CancelLeak` and `DuplicateOnRetry` (0/50)** because uniform choice spent 67% of steps on no-op `cancelPending` and hit a blocked submit in only 0–1/50 traces—even though `--observation canceledWhileBlocked` passed at 2,000 samples! Adding semantic enabling guards + running 500 traces (still only **0.13–0.29 s** replay!) raised C2 mutant catches to 11–97/500 reliably across seeds. **Therefore, `pkg/mbt` must compute action/outcome histograms and `Reaching(traces, pred)` scenario counts directly over the replayed MBT trace set, not rely on a separate high-budget reachability run.**

5. **Claim-scoped evidence keeps Vergo honest.**
   Never merge `proved_unbounded` (Lean), `checked_bounded` (Apalache), `simulated` (Quint Rust), and `conformance_passed` (Go MBT / Trace Validation) into one green bit. Every Quint claim must record finite domain bounds, max steps, seed, trace count, scenario coverage counts, and the explicit hand-reviewed refinement boundary to Go.

6. **Concrete `pkg/itf` + `pkg/mbt` API requirements exposed by unscripted replay (Q-E):**
   - `pkg/itf`: exact `#bigint` decoding (`Uint64`/`*big.Int`, never `float64`), canonical sorted `#set`, non-string `#map`, accumulating typed `PickReader`, numeric `{seq}` directory loader.
   - `pkg/mbt`: `Driver[S]{Reset, Step, Snapshot, Close}` (`Close` is mandatory so `synctest` bubbles exit cleanly after mutant divergence), per-trace `synctest.Test` + `synctest.Wait()` after every step, `Observe` projection for hidden model state, driver-error vs. SUT-mismatch separation, and a campaign runner that handles Quint CLI traps (`--seed` resets `--max-samples` default to 1; `--out-itf` requires an existing parent directory; `mbt::nondetPicks` uses flat global pick names).

---

## Recommended Vergo Building Blocks (Phased Path to Distributed Go)

Each block starts on single-process concurrent Go and extends directly to networked distributed protocols without throwaway work:

| Phase | Building block | Single-process Go role | How it scales to distributed networked Go |
|---|---|---|---|
| **1. Core Go ↔ Quint library** | `pkg/itf` + `pkg/mbt` (from Q-A + Q-C + Q-E) | Lossless ITF codec (`#bigint`, `#set`, `#map`, sum types), accumulating `PickReader`, `Driver[S]{Reset, Step, Snapshot, Close}` with `Observe` projection, sorted field diff, per-trace `testing/synctest` bubble mode, and built-in action/scenario coverage gating (`Reaching`). | Add a virtual in-process `net.Conn`/RPC router inside `synctest` so Quint drives `Deliver`/`Drop`/`Partition`/`Crash`/`AdvanceClock` across multi-node Go services in milliseconds. |
| **2. Trace validation engine** | `pkg/trace` + `specs/engine.qnt` (from Q-B) | Atomic `[invoke, return]` recorder, `Begin(events...)` multi-step splitting, quiescent-cut segmenter (avoids Quint typecheck blowup), watchdog `pending` liveness events. | Ingest real structured RPC/state logs from multi-process integration/chaos tests and validate observed distributed executions against the same Quint protocol spec. |
| **3. Quint runner & evidence** | `internal/quint` + `internal/evidence` extension (from Q-D + Q-E) | Tiered CLI (`vergo model check/sim/replay`): `typecheck` → Rust sim + per-goal `--observation` anti-vacuity gate + Go `Reaching` coverage → optional Apalache BMC → Go conformance; emits unified JSON evidence packet with claim tiers and SHA-256 digests. | Same evidence envelope links Lean proofs of local node kernels (`Move`, ballot/quorum math) with Quint protocol checks and multi-node conformance traces. |
| **4. Reusable Quint spec kit** | `specs/lib/` (agent building blocks) | Pre-tested Quint templates with enabling guards and boundary domains for mutex/two-phase reserve, bounded cancellation queues, and TTL leases with monotonic fencing tokens (plus Choreo evaluation for message passing). | Add composable fault modules: lossy/reordering/partitionable network, crash-recovery (durable vs. volatile state), bounded clock skew, and leader-lease/outbox/2PC archetypes. |

---

## Remaining Open Question

1. **Agent trial (Milestone 3 style):** Both initial technical questions (unscripted randomized MBT behavior and Quint 0.35's `--witnesses` replacement) are now answered by [Track Q-E](tracks/qe-randomized-mbt/report.md). Once Phase 1 (`pkg/itf`, `pkg/mbt`, `internal/quint`) exists as thin packages, run a small controlled trial giving fresh agent sessions a frozen concurrent Go package + reviewer-owned invariants & observation/coverage gates to see whether agents stall on Quint modeling (e.g., enabling guards), driver wiring, or counterexample repair.
