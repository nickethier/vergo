# Q-E — Unscripted randomized `--n-traces=50` MBT inside `testing/synctest`

Go 1.27.0, Quint 0.35.0 (`--backend=rust --mbt`), fixtures C1–C3 unmodified. Apalache not run.
Quint specs have **no phase counter and no action script**: `step = any { … }` with real `nondet` picks.
Each fixture/seed generates **50 traces × 30 steps once**; the clean SUT and every mutant replay the same 50 traces, each trace in its own `synctest.Test` bubble.
Everything below is copied from `results/` (`go-test.log`, `go-test-race.log`, `summary-*.txt`, `sensitivity-500traces.txt`). `go vet ./...` and `go test -v -race -count=1 ./...` both pass (27.7 s with `-race`). No `*.itf.json` remains in the repo (all traces are in `t.TempDir()`).

## 1. Mutant matrix (caught = traces with ≥1 state mismatch, out of 50)

`first` = trace index / step index of the first mismatch. Replay = wall time for 50 traces (non-race run; `-race` run in §1.1).

| Fixture / variant | seed 1 caught | seed 1 first | seed 42 caught | seed 42 first | Verdict |
|---|---|---|---|---|---|
| **C1 `transfer_bounded`** (a0,b0 ∈ 0..5) Clean | 0/50 | – | 0/50 | – | **passes 50/50** |
| LockGapTOCTOU | 0/50 | – | 0/50 | – | **missed** |
| DoubleCommit | 35/50 | t1 s16 commit | 30/50 | t0 s5 commit | caught |
| OverflowKernel | **0/50** | – | **0/50** | – | **missed** |
| **C1 `transfer_edge`** (B ∈ {0,1,2,max-6,max-3,max-1,max}) Clean | 0/50 | – | 0/50 | – | **passes 50/50** |
| LockGapTOCTOU | 0/50 | – | 0/50 | – | **missed** |
| DoubleCommit | 23/50 | t1 s16 commit | 27/50 | t0 s5 commit | caught |
| OverflowKernel | **20/50** | t3 s17 reserve | **12/50** | t2 s8 reserve | caught (only with boundary-seeded domain) |
| **C2 `workqueue`** (pure uniform `any`) Clean | 0/50 | – | 0/50 | – | **passes 50/50** |
| CancelLeak | **0/50** | – | **0/50** | – | **missed** |
| DropOnClose | 4/50 | t9 s11 finishWorker | 2/50 | t8 s19 finishWorker | caught (weak) |
| DuplicateOnRetry | **0/50** | – | **0/50** | – | **missed** |
| **C2 `workqueue_guarded`** (enabling guards only) Clean | 0/50 | – | 0/50 | – | **passes 50/50** |
| CancelLeak | 2/50 | t0 s6 cancelPending | 1/50 | t4 s5 cancelPending | caught (weak) |
| DropOnClose | 6/50 | t0 s11 finishWorker | 7/50 | t2 s11 finishWorker | caught (weak) |
| DuplicateOnRetry | 1/50 | t0 s7 submit | **0/50** | – | seed-dependent |
| **C3 `lease`** Clean | 0/50 | – | 0/50 | – | **passes 50/50** |
| UnfencedWrite | 27/50 | t1 s26 write | 34/50 | t0 s10 write | caught |
| ZombieRenew | 33/50 | t1 s19 renew | 35/50 | t0 s7 renew | caught |
| BlindRelease | 48/50 | t0 s8 release | 47/50 | t0 s9 release | caught |

Clean: 5 specs × 2 seeds = **10/10 campaigns pass 50/50** with 0 driver errors. 9 mutants: 5 reliably caught on both seeds (C1 DoubleCommit, C1 OverflowKernel *edge domain only*, C3 ×3), C2 DropOnClose caught but weakly (2–7/50); **C1 LockGapTOCTOU missed, C1 OverflowKernel missed with bounded balances, C2 CancelLeak and DuplicateOnRetry missed in the pure unscripted spec**.

### 1.1 Timing (50 traces, 30 steps = 1500 steps/campaign)

| | Quint generation | replay, 50 traces (no race) | replay (`-race`) |
|---|---|---|---|
| C1 transfer | 641–672 ms | 7.5–12.8 ms | 57–92 ms |
| C2 workqueue | 896–921 ms | 26–30 ms | 243–274 ms |
| C2 guarded (traces end early: 613 / 610 states) | 745–755 ms | 13–15 ms | 112–123 ms |
| C3 lease (virtual `time.Sleep`) | 645–653 ms | 6–15 ms | 54–117 ms |

Replay is 0.1–0.6 ms/trace even though C3 sleeps ~11 virtual seconds/trace (≈280 ticks of avg 2 s per 50 traces) and C2 uses real goroutines, channels and contexts. Generation (a Quint CLI process, includes startup and typecheck; not split) dominates and is ~30–100× the replay; total wall for 50 traces ≈ 0.7–0.95 s.

### 1.2 Action coverage (steps(traces containing it), 50 traces, seed 1)

- transfer: abort 532(50) commit 493(50) reserve 475(50). Outcomes: **reserve ok=true only 96/475, commit ok=true 43/493, abort ok=true 36/532** (bounded). Most steps are rejected no-ops; `commit` ever succeeded in 35/50 traces.
- lease: acquire 288(50) release 307(50) renew 313(50) tick 279(50) write 313(50). Successful `renew` was 12/313, successful `release` 21/307.
- workqueue (pure): cancelPending 1010(50), submit 400(50), closeStart 50(50), **finishWorker 40(31)**. 67 % of all steps are `cancelPending` (almost always a no-op: once 8 submits are used it is the only enabled action besides one `closeStart`).
- workqueue_guarded: submit 400, finishWorker 158, closeStart 50, **cancelPending 5(3 traces)**; traces average ~12 states because Quint ends a trace when no action is enabled.

Scenario reach per 50 traces (seed 1 / seed 42), which explains the catch rates:

| scenario | pure wq | guarded wq |
|---|---|---|
| a submit blocked on the full buffer | 0 / 1 | 9 / 4 |
| cancel hit a blocked submit | 0 / 0 | 2 / 1 |
| close with jobs still queued | 4 / 2 | 6 / 7 |
| transfer_edge: B near max at some state | 35 / 28 | – |
| lease (columns = seed 1 / seed 42): expired lease, `nextToken≥2`, `storeMaxToken≥2` | 47 / 45 / 43 | 47 / 45 / 45 |

Mutant catch counts equal the scenario counts (CancelLeak = cancel-hit-blocked; DropOnClose = close-with-queued; OverflowKernel = near-max-B + big-enough reserve).

### 1.3 Seed sensitivity and scale (`results/sensitivity-500traces.txt`, `QE_NTRACES=500`)

| variant | 50 traces s1 / s42 | 500 traces s1 / s42 |
|---|---|---|
| transfer_edge OverflowKernel | 20 / 12 | 132 / 100 |
| workqueue CancelLeak | 0 / 0 | 2 / 0 |
| workqueue DuplicateOnRetry | 0 / 0 | 1 / 0 |
| workqueue DropOnClose | 4 / 2 | 37 / 50 |
| guarded CancelLeak | 2 / 1 | 14 / 13 |
| guarded DuplicateOnRetry | 1 / 0 | 14 / 11 |
| guarded DropOnClose | 6 / 7 | 97 / 96 |

Seed matters only for rare scenarios (hit rates ≤ 4 %); 50 traces of C2 is a coin flip, 500 traces (~0.13–0.29 s replay) makes the guarded model reliable. Clean and LockGapTOCTOU stay 0 at every scale.

## 2. Honest analysis

**What unscripted MBT does well:** C3 (virtual-clock lease) is the best case — 5 actions that are always enabled and mostly meaningful, token picks drawn from `0..nextToken+1` produce stale/current/future/zero tokens naturally, and `time.Sleep` inside `synctest` advances the virtual clock ~11 s per trace at no wall cost (0.1–0.3 ms/trace). All three mutants are caught in 27–48 of 50 traces within the first 26 steps. C1 `DoubleCommit` also needs no tuning.

**What it does not do:**
1. **`LockGapTOCTOU` is not reachable by serial replay** (0/50 on 4 campaigns, and 0/500). Random action sequences do not create concurrency. This stays the job of Reverse Trace Validation (Q-B). A driver could launch overlapping `Reserve` calls, but then the model must define a concurrent transition, which is no longer a simple `any { … }`.
2. **`OverflowKernel` is missed by standard bounded balances** (0/50 both seeds). It needs `B + reserved + n > 2^64`; with 0..5 balances that is unreachable (`rejectedForOverflow` is "not observed" in `TestReachability`). It is caught once the model author seeds B near `maxUint64` (20/50, 12/50). That is the author injecting the bug class into the domain; random testing did not discover it. Lean remains the right tool for the kernel (Q-D).
3. **Uniform choice over `any` branches is a weak scheduler for protocol bugs.** The pure C2 spec has no useful pressure: `closeStart` is picked with p≈¼ per step so Close happens in all 50 traces, usually after 1–3 submits; 8-attempt cap makes `cancelPending` the dominant (no-op) action; the worker finishes before the buffer fills. Result: blocked submit in 0–1/50 traces, CancelLeak and DuplicateOnRetry **missed**. Reachability exists (Quint's `--observation` finds `canceledWhileBlocked` in ≤2000 samples), but not at the 50-trace budget.
4. **Enabling guards help but are a design decision.** `workqueue_guarded` adds only semantic guards (cancel needs a pending submit; Close needs ≥5 attempts). It raises blocked-submit reach from 0→9 traces and catches CancelLeak 2/1 and DuplicateOnRetry 1/0 of 50 — still thin at 50, usable at 500. Guards also shorten traces (deadlock ends the run).
5. **Specs are bigger than the code they check.** Specs 328 lines, drivers 305 lines, for ~400 lines of fixtures. C2's model needed a "run-to-quiescence" `settle` fold to mirror what `synctest.Wait()` does in the SUT.

### Driver ergonomics: what broke and what boilerplate emerged
- `quint run --seed=S --n-traces=50` **fails**: `--n-traces (50) cannot be greater than --max-samples (1)` because `--seed` makes `--max-samples` default to 1. Fix: pass `--max-samples=N`.
- `--out-itf=dir/trace_{seq}.itf.json` with a missing directory crashes the Node wrapper (`ENOENT … Failed to parse data from Rust evaluator`). Create the dir first; `{seq}` starts at 0.
- `mbt::nondetPicks` is **one flat record of every `nondet` in the module** (`None` for the actions not taken). Pick names are therefore global; the driver must key off `actionTaken`, and an unrelated action using the same name with another type is silently ambiguous. Names were made unique per action (`sid`, `victim`, `fid`, `rOwner`, …).
- Typed pick extraction was needed on every action; the accumulating `PickReader` (`String/Uint64/Int`, one `Err()`) cut the per-action error handling to one check. Bigints in picks (`b0 = max-3` > int64) require `Uint64`; `float64`/`int` decoding would have corrupted exactly the edge cases.
- **Hidden / derived state needs a projection**: `held` (lease the coordinator still remembers after expiry) and `queue` (channel contents; Go only exposes `len`) cannot be snapshotted. `mbt.Options.Observe` limits comparison to observable vars; derived vars (`hasActive`, `queued`) are duplicated in the model so the Go snapshot can compare them.
- **Canonical collections:** `#set` must decode to a sorted slice and Go must emit the same; empty Go sets must be `[]` not `null` (`nonNil`), maps `{}` not nil. `mbt.SortedKeys` was needed repeatedly.
- **Every action records `ok`** (the SUT's boolean return) so rejected calls are compared; the driver stores the last return in a field.
- **Quiescence & teardown:** each step must `synctest.Wait()` before the snapshot (the runner does it), and `Driver.Close()` is mandatory: a bubble cannot exit with blocked goroutines, and after a mutant divergence the queue driver still has pending `Submit`s, blocked workers and an in-progress `Close`. The driver releases them with `close(stop)`, `Close(ctx)` and cancelling every context.
- **Quint authoring traps:** no map delete and no `List.map`/`exists`/`toSet`, `.then` does not exist, `set` is a reserved builtin name; observations must be declared in the module; modules with vars are shared by `import M.*` (used to build bounded/edge and pure/guarded variants of one step relation).

### What `pkg/itf` + `pkg/mbt` must provide in Phase 1
1. Lossless ITF decode: `#bigint` → exact (`json.Number`/`*big.Int`), `#set` → canonical sorted, `#tup`, `#map` with non-string keys, variants `{tag,value}`, fail-closed on `#unserializable`; `ReadDir` ordered by numeric `{seq}`.
2. `Picks` with an accumulating typed reader (`String/Int/Uint64/BigInt/Bool` + `Err()`); pick presence is per action, not per spec.
3. Generic `Driver[S]{Reset, Step, Snapshot, Close}` always run inside a bubble; runner = one `synctest.Test` per trace, `synctest.Wait()` after every step, panic recovery, `Close()` + final `Wait()` guaranteed, distinguishing **driver error** from **SUT mismatch**.
4. State comparison with an **`Observe` projection** and field-level diff with path (`attempts[2].status: want "canceled", got "pending"`), reporting trace index, step, action and picks of the first mismatch.
5. A **campaign API** that wraps `quint run … --n-traces --max-samples --seed --out-itf` into a temp dir, validates the trace count, and surfaces Quint's stderr (the two CLI traps above).
6. **Coverage accounting built in**: action histogram (steps and traces), outcome histogram per action, and `Reaching(traces, pred)` scenario counts over the *actual MBT traces*. Without it, "50/50 clean" is meaningless (e.g. pure C2: Clean 50/50 while a blocked submit occurred in 0–1 traces).
7. Mutation-style expectations are per `(seed, trace budget)`; make hit-rate a reported number, not a boolean, and gate on "goal reached ≥ k traces" before trusting a clean pass.
8. Spec-kit guidance: domains must include boundary values (near-max balances, token 0, stale tokens), actions need enabling guards that avoid no-op domination, and a real concurrency scenario needs a different mechanism (Q-B).

## 3. Quint 0.35.0 `--witnesses` and the reachability API (Open Question #2)

Verified by `TestWitnessesDeprecated`, `TestWitnessesOutJSONHasNoCounts`, `TestReachability` (`results/go-test.log`) plus manual probes.

- **`--help`:** `--witnesses  space separated list of expressions to report on (counting for how many traces each one is true) [deprecated: declare observation definitions, or use --observation]`.
- **Runtime message (verbatim):** `Warning: --witnesses is deprecated. Declare observation definitions in the spec, or use --observation to stop at the first trace that reaches one.`
- **Fail-open and count-free:** an unreachable witness (`nextToken >= 99`) prints `[warning] No violation found, but no trace reached nextToken >= 99 (48ms at 4167 traces/second).` with **exit code 0**. With `--out`, the JSON is the generic evaluation document (keys `effects errors modules seed stage status table trace types warnings`) with `status:"ok"` and **no witness data at all**. So the deprecated flag is neither machine-readable nor a gate, and counts like Q-D's 0/6 vs 202–1,860/2,000 exist only in console text.
- **Replacement: `observation` definitions + `--observation NAME`.** Machine-readable contract (what `mbt.Reach` parses, fail-closed on anything else):
  - reached → exit **0**, `--out` JSON `status:"observed"`, plus `trace` and `seed`;
  - not reached → exit **1**, `--out` JSON `status:"not observed"`, `message:"Observation not reached"`, `seed`; console `error: Observation not reached`.
  - Observed results in this track: 13 of 14 goals observed in 2000 samples; `transfer_bounded/rejectedForOverflow` → `not observed`/exit 1 (correctly flags the bounded domain as unable to exercise overflow); `transfer_edge/rejectedForOverflow` → observed. Each run takes 0.5–1.45 s.
- **Caveats the gate must handle:** (a) several `--observation` flags stop at the *first* one reached and succeed if **any** is reached, so each goal needs its own process (manual probe: `--observation reachable --observation never` → exit 0); (b) observations merely *declared* in the spec but not passed with `--observation` only produce a warning with exit 0 (manual probe), so they do not gate anything; (c) there are **no counts**, only boolean reachability.
- **Recommended API:** (1) `quint.Reach(spec, main, obs, seed, samples, steps)` = one `quint run --observation X --out F` per goal, require `(exit, status)` ∈ {(0,"observed"), (1,"not observed")}, else fail closed; (2) hit-rate/coverage computed in Go over the *actual* ITF traces with `mbt.Reaching(traces, pred)`; (3) run the reachability gate at the **same sample budget as the MBT campaign**: here Quint observed `canceledWhileBlocked` for the pure C2 spec at 2000 samples while the 50-trace campaign reached it in 0/50, i.e. the gate passed and the campaign was still blind.
