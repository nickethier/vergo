# Q-B — Reverse trace validation (real Go runs → Quint decides)

Environment: Go 1.27.0, Quint 0.35.0 (`quint run --backend=rust`, no Apalache), 16 cores, `go test -race`
(tests set `GOMAXPROCS(4)` unless stated). Reproduce:

```sh
export PATH="/usr/local/go/bin:$HOME/.elan/bin:$PWD/../../node_modules/.bin:$PATH"
cd research/quint/tracks/qb-trace-validation && go test -v -race -count=1 ./...
```

Final run: all 43 tests and subtests pass, 78.6 s wall. Three further consecutive `-race -count=3` runs (129 PASS lines, 0 failures,
230 s) showed no flakes in any asserted outcome. One earlier run failed once, in the
`UnfencedWrite/racingWritesOnly` probe, which I had wrongly asserted deterministic. It is now a measurement (see C3 below).

## 1. What was built

| Piece | Role | Size |
|---|---|---|
| `traceval/trace.go` | Recorder. `Begin/Do/Concurrently/Observe` stamp each call with an invocation and a response from one atomic counter. | 118 Go lines |
| `traceval/format.go` | `Event`/`Q`: reflection renders Go values (structs, `map[string]bool`→`Set`, maps→`Map`) as Quint expressions. | 102 |
| `traceval/check.go` | Builds the real-time precedence order, cuts it at quiescent points, generates `check.qnt` in `t.TempDir()`, runs `quint run --invariant=alive`, and turns the ITF counterexample into a diagnosis. | 235 |
| `traceval/specs/engine.qnt` | Generic linearizability search, polymorphic over spec state and event. | 25 Quint lines |
| `specs/{transfer,queue,lease}.qnt` | Protocol specs: `State`, `Event`, `initial`, `transition(s, ev): Set[State]`. | 52 / 66 / 77 |
| `{transfer,queue,lease,blowup}_test.go` | Concurrent harnesses (wrapper only). | 118 / 224 / 244 / 30 |

**Method.** A trace is a history of operations, each with an interval `[invoke, return]`. Quint is asked whether some order of the
operations (a) respects real-time precedence (op A precedes B if A returned before B was invoked) and (b) is accepted step by step by
`transition`. The search advances a set of configurations `(spec state, done ids)` one operation per `quint run` step. Equal
configurations collapse, so it is memoized for free. The invariant `alive = configs ≠ ∅` fails at the first step where no candidate
history survives. The checker is deterministic: no random choice and no Apalache. `quint run` is used purely as an evaluator.

Generated `.qnt` and `.itf.json` files live only in `t.TempDir()`. No generated files are left in the repo.

Stamps are taken *outside* the call, so recorded intervals are at least as wide as the real ones. That can only weaken precedence
constraints, which means it can hide a violation but never invent one (no false alarms from stamping).

## 2. Outcome matrix (scoring rubric: outcome, Go invasiveness, harness size, cost, counterexample, blind spots)

Cost = wall time of the single `quint run` for that trace, including ~0.8 s Node/Quint startup, from the final run (Go replay of the
scenario takes a few ms to ~0.5 s). All rows: **Go invasiveness = zero edits to the SUT**. Harnesses use wrappers around public calls.
C2 also wraps the *user-supplied* `process` callback to emit `Start`/`Finish`, which needs no SUT change.

| Fixture / variant | Outcome | Trace | Quint time | Evidence |
|---|---|---|---|---|
| **C1 transfer** Clean | `passed_clean` | 484 ops | 4.45 s | |
| C1 `MutantLockGapTOCTOU` | `mutant_caught` | 484 | 3.79 s | Two reservations for one unit both succeeded in 9/32 rounds. Scheduler sweep (16 rounds each): GOMAXPROCS=1 → 16/16, 2 → 6/16, 8 → 5/16 (earlier run: 14/16 at 2). Caught every time, and the Quint verdict matched the Go-side oracle in all three settings. |
| C1 `MutantDoubleCommit` | `mutant_caught` | 484 | 3.85 s | Second concurrent `Commit` returned true. Deterministic. |
| C1 `MutantOverflowKernel` | `mutant_caught` | 484 | 3.93 s | `Reserve` of 1 with B = 2⁶⁴−1 returned true. Deterministic, sequential. |
| **C2 workqueue** Clean | `passed_clean` | 522 | 3.09 s | |
| C2 `MutantCancelLeak` | `mutant_caught` (two independent ways, below) | 516 | 2.99 s | |
| C2 `MutantDropOnClose` | `mutant_caught` | 472 | 2.64 s | Drained jobs were dropped in 4/4 drain rounds. Even the dedup rounds catch it: `CloseDone` while `retry` is still queued. |
| C2 `MutantDuplicateOnRetry` | `mutant_caught` | 552 | 2.69 s | The job ran twice in 19/32 rounds (14–21/32 across runs). Two `ok` for one id has no legal order. |
| **C3 lease** Clean | `passed_clean` | 197 | 1.74 s | |
| C3 `MutantUnfencedWrite` | `mutant_caught` | 197 | 1.69 s | The *sequential* stale write after the current holder's write is rejected (0.86 s on a 9-op trace). **Racing-pair-only probe: `flaky`**, see below. |
| C3 `MutantZombieRenew` | `mutant_caught` | 197 | 1.70 s | Both the expired-lease renew and the stale-token renew are accepted by the mutant. Deterministic. |
| C3 `MutantBlindRelease` | `mutant_caught` | 197 | 1.78 s | Right owner with stale token, and wrong owner. Deterministic. |

**Answers to the specific questions.**

* **Does a real concurrent run catch `LockGapTOCTOU`?** Yes, reliably, but note that the fixture's `runtime.Gosched()` inside the gap makes the
  window enormous. Even at GOMAXPROCS=1 the race manifests in every round. A gap with no yield/IO would be far rarer, and this method
  would then be only as good as the stress that triggers it. It gives no proof of absence.
* **`DuplicateOnRetry` and `DropOnClose`:** both caught by real goroutines. `DuplicateOnRetry` needs the race (14–21/32 rounds raced,
  so one trace is essentially always enough). `DropOnClose` needs only that jobs be queued behind a busy worker at `Close`. It showed
  up even with a one-job queue in the dedup rounds, and drain-only caught it 4/4.
* **`CancelLeak` (hang/liveness):** a naive harness *deadlocks the test itself*. My first run hung until the 300 s tool timeout, because
  the mutant's pre-canceled `Submit` filled the 1-slot buffer and the next plain `Submit` then blocked forever. A trace checker cannot
  represent "never returned", so the harness needs a watchdog. `submitWithin` records a call that is still blocked after the patience
  period as `Submit(id, "pending", …)`, an event no spec transition accepts (a bounded-liveness check). Verdicts:
  - blocked-submit-only: `pending` after cancel + 300 ms → caught (0.82 s, 11 ops);
  - pre-canceled-only: mutant returns `ok` where the spec requires cancel → caught (safety, no timeout needed);
  - clean blocked-submit-only: `canceled` → passes.
  
  Latency is dominated by the patience window: 300 ms for the targeted probe, 1 s generic watchdog. Abandoned goroutines are freed because `Close`
  wakes blocked submitters. Without that they would leak.

### C3 `UnfencedWrite` is a real blind spot of racing-only traces

If the only evidence is a concurrent pair `Write(old)` ‖ `Write(current)`, the mutant's outcome "both accepted" is also a legal history of
the clean code (old write linearized first). Whether it is flagged depends on whether the two calls happened to overlap and which ran
last. Four isolated 8-trial measurements gave caught 5/8, 3/8, 4/8, 6/8 (plus the earlier single-trace miss that exposed the problem). Classification: `flaky`/mostly
`mutant_missed` for that probe. Adding one *sequential* stale write made the same mutant deterministically caught. The lesson is that
trace validation is only as strong as the observations: sequential "late" operations after known-superseded holders are worth more
than raw concurrency.

## 3. Linearization-point challenges (what was actually hard)

1. **Linearization points are not observable.** Recording `[invoke, return]` and letting Quint search orders avoids guessing.
   Guessing (logging inside the critical section) would be invasive, and I chose not to.
2. **Calls spanning several atomic steps need splitting.** `Close` sets `closed` early but returns only after draining. Modelled as one
   atomic event, the clean code produced *false alarms* (a `Submit` returning `ErrClosed` mid-drain). The spec splits it into
   `CloseBegin` and `CloseDone`, both given the whole call interval, with `CloseDone` guarded by "closed ∧ queue empty ∧ nothing running".
   `Trace.Begin()`'s `end(events...)` exists for this.
3. **Hook events lag the real transition.** `Start`/`Finish` are recorded from the process callback, after the dequeue and before the
   `completed++`. Spec guards were therefore written to be sound under lag: a `canceled` result is allowed only if the ctx was already
   cancelled *or* the spec queue is full (spec queue ⊇ channel contents), and `ok` is not required to fit capacity. Snapshots are only
   compared after `Close` has returned.
4. **Weak guards cost detection power.** FIFO order, worker count and "ok only if room" are deliberately not asserted, to avoid
   false alarms. A bug confined to those slips through.
5. **Time.** The lease reads `time.Now()` internally. The spec abstracts time into 50 ms units, and `Advance(2)` is emitted only after a real sleep
   of 100 ms. Short leases (1 unit) are never asserted unexpired and long leases (1 h) are never asserted expired, so no check sits on a
   boundary and nothing flaked. Cost: tests really sleep (~0.1 s each), and a stalled goroutine between a short `Acquire` and the sleep could
   in principle expire a lease early (the spec would then believe it unexpired).
6. **Suspected non-linearizability of the *clean* `Submit`, not exercised.** From reading the code: `Submit` publishes `seen[id]` before
   enqueue, so a duplicate submitter can get `ErrDuplicate` for a submit that is then canceled and rolled back. No atomic-operation
   spec can explain that history. The harness never submits the same id concurrently with a cancellation, so I did not confirm it
   empirically. A faithful spec would need explicit in-flight claims.

## 4. Quint speed and ergonomics

* **Startup floor ≈ 0.8 s per check** (Node + parse/typecheck + Rust backend). 9–11-op traces take 0.8–0.9 s.
* **The type checker, not the search, was the bottleneck.** Emitting the trace as one big list-of-records literal made `quint typecheck`
  superlinear: 484 ops took 32 s and 964 ops ≥ 72 s (first attempt timed out at 300 s). Emitting each quiescent segment as its own
  `pure val` built with a monomorphic `op(...)` constructor cut this to 4 s / 13 s. Cutting at quiescent points also keeps the
  per-step search tiny. Rule of thumb: keep generated Quint data in many small definitions.
* **Search cost vs overlap.** Real-goroutine traces overlap little: clean lease runs with 40→128 ops and up to 5 goroutines took
  1.0→1.35 s. The synthetic worst case (`TestSearchBlowup`: n fully overlapping, mutually commuting writes) shows the expected 2ⁿ
  growth: n=6 → 0.9 s, 9 → 1.2 s, 12 → 5.5 s. Heavily contended histories (≳14 simultaneously open ops) would need partial-order reduction
  or sampling.
* **Counterexamples** are good for *diagnosis*: Quint reports the segment where linearization died, the operations that could not be
  applied (e.g. `cannot apply Reserve(("b", 1, true))`) with their stamps, and a surviving state. They are *not* deterministic Go reproducers:
  the interleaving that produced a race is not replayable. Sequential causes (DoubleCommit, ZombieRenew, BlindRelease, Overflow) do
  translate directly into a reproducer script.
* Quint 0.35 papercuts: no one-shot "evaluate this expression" command, so a deterministic `init/step` machine plus `--invariant` is
  used instead; `next` is a reserved name; the ITF `bigint`/`#set`/`#map` encodings must be decoded for diagnostics; Quint's sum types
  with tuple payloads work well as a trace alphabet, and polymorphic `Op[e]`/`Config[s]` let one engine serve all specs.

## 5. False positives / negatives and blind spots

* **False positives (clean rejected): none observed** in 4 full-suite runs, but only because the specs were made sound under the effects
  above (interval widening, hook lag, split Close). Each was found by failing on clean code first, e.g. the atomic `Close` model.
  A spec bug and a code bug look identical to the checker.
* **False negatives:**
  - races that never manifest in the run (probabilistic; 9/32 rounds at 4 procs for LockGap, so fine here, but a rarer window would
    need far more stress);
  - histories legal under *some* order (UnfencedWrite racing-only);
  - properties the recorded events don't carry (data races/memory ordering are `-race`'s job; the recorder's own atomics add
    happens-before edges, which can **mask** SUT data races, a real caveat of wrapper-based recording);
  - liveness beyond a timeout (a `pending` verdict is only "slower than 300 ms/1 s");
  - weak guards (FIFO, capacity on `ok`, ctx-error `Close`, which is not modelled).
* **Trust boundary:** the Go compiler, the recorder, the event renderer, the spec, and Quint's evaluator. The spec is
  hand-written separately from the Go code and is reviewed by reading, not proved against the SUT. This direction needs no seams
  in the SUT but verifies only the executions you drive, and only at the granularity your wrapper can observe.

## 6. Takeaways for Vergo

1. Reverse trace validation works on **unmodified** idiomatic Go (zero SUT edits) and caught all 9 seeded defects in the full-suite
   traces. The exception is a probe design with racing-only evidence (UnfencedWrite), which is flaky.
2. A reusable `pkg/trace` needs: interval recording with `Begin(events...)`, quiescent-cut segmentation, a `Q()` value renderer,
   a watchdog convention for "pending" events, and the engine module. All of this is ~450 Go + 25 Quint lines here.
3. Spec design, not tooling, is the hard part. Atomic-per-call specs are wrong for calls like `Close`/`Submit`. Specs written
   as call/return protocols are the safer default.
4. It complements forward MBT: it validates what real schedulers do, while forward MBT explores schedules the scheduler would
   rarely hit. Combine with sequential "late operation" probes to avoid the racing-only blind spot.
