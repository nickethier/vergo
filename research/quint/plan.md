# Quint + Go Verification — Research Plan

Draft 0.1 · Targeted prototypes for concurrent Go and layered Lean + Quint verification

## 1. Decision we need to make

Can we extend Vergo beyond Lean function proofs into a layered Go verification toolkit—using **Lean** for unbounded pure/local algorithmic kernels and **Quint** for concurrent (and later distributed) state-machine logic—and which **code ↔ spec conformance direction** works best for idiomatic Go and coding agents?

Start with **single-process concurrent Go building blocks** that directly foreshadow distributed networked protocols (two-phase reservation, bounded cancellation-aware worker queues, and TTL leases with monotonic fencing tokens). Challenge every conformance strategy against the same frozen Go corpus and nine seeded mutants.

## 2. Frozen single-process concurrent corpus

All fixtures live in `research/quint/fixtures` as ordinary, idiomatic Go with no test-harness-specific refactoring baked in. Keep originals read-only during track runs.

| ID | Package | Concurrent Go building block | Seeded negative controls (mutants) |
|---|---|---|---|
| **C1** | `fixtures/transfer` | Two-phase `Reserve`/`Commit`/`Abort` ledger wrapping Vergo's pure `Move(Pool, uint64)` kernel | **C1-M1** `LockGapTOCTOU` (unlock between check and reserve)<br>**C1-M2** `DoubleCommit` (commit fails to prevent replay/double-debit)<br>**C1-M3** `OverflowKernel` (`MoveWrap` drops destination overflow guard — tests Lean vs Quint boundary) |
| **C2** | `fixtures/workqueue` | Bounded worker pool (`chan`, `select`, `context.Context`, `sync.WaitGroup`) with deduplication and draining `Close` | **C2-M1** `CancelLeak` (`Submit` ignores `ctx.Done()` when full)<br>**C2-M2** `DropOnClose` (`Close` cancels workers before draining accepted jobs)<br>**C2-M3** `DuplicateOnRetry` (racy dedup check allows duplicate execution) |
| **C3** | `fixtures/lease` | Single-node TTL lease coordinator (`time.Now`) with monotonic fencing tokens and fenced `Store.Write` | **C3-M1** `UnfencedWrite` (`Write` ignores monotonic token check)<br>**C3-M2** `ZombieRenew` (`Renew` checks owner but not token/expiry)<br>**C3-M3** `BlindRelease` (`Release` clears active lease without verifying token) |

## 3. Code ↔ Spec directions under evaluation

| Track | Directory | Strategy | Primary question |
|---|---|---|---|
| **Q-A** | `tracks/qa-forward-mbt` | **Forward MBT ("Quint Connect for Go")**: Quint generates ITF traces (`--mbt --out-itf`), a Go `Driver[S]` replays actions and diffs `Snapshot()` at every step. | How much boilerplate and Go refactoring does step-driven MBT require on idiomatic concurrent Go (especially channels/timers)? Which mutants does it catch vs. miss? |
| **Q-B** | `tracks/qb-trace-validation` | **Reverse Trace Validation**: Real concurrent Go runs natively (`-race`/stress), emits structured transition traces, and Quint checks whether observed executions satisfy the spec. | Can Quint validate real concurrent Go traces cleanly without invasive seams? How painful are linearization points, state-space blowup, and counterexample diagnostics? |
| **Q-C** | `tracks/qc-synctest-hybrid` | **`testing/synctest` + Quint Hybrid**: Quint drives coarse external actions, cancellations, and virtual time advances while *real* Go goroutines, channels, and `time.Now()` execute inside Go 1.27's `testing/synctest` bubble with `synctest.Wait()` quiescent snapshots. | Does `testing/synctest` eliminate the fake-clock / fake-goroutine friction of Q-A while staying deterministic? Which non-blocking races does `synctest.Wait()` miss? |
| **Q-D** | `tracks/qd-lean-quint-layer` | **Layered Lean + Quint Composition & Anti-Vacuity**: Prove C1's `Move` kernel unbounded with existing `vergo check -profile move`, verify the concurrent shell with Quint (`run` + Apalache `verify` + `--witnesses` anti-vacuity gate), and prototype a structured agent diagnostic/evidence packet. | How cleanly do Lean (unbounded `uint64` arithmetic) and Quint (bounded concurrent interleavings) compose? What stays in the trust boundary, and what catches vacuous specs? |

## 4. Scoring rubric (every track reports the same table)

For each fixture/mutant attempted, record:
1. **Outcome**: `passed_clean`, `mutant_caught`, `mutant_missed`, `blocked`, or `flaky`.
2. **Go invasiveness**: zero edits to SUT / wrapper only / hook or clock injection / refactored SUT.
3. **Harness size**: lines of Quint spec + lines of Go bridge/driver code.
4. **Execution cost**: wall time for simulation, Apalache (if used), and Go replay.
5. **Counterexample quality**: does a failure yield a minimal, deterministic Go reproducer?
6. **Trust boundary & blind spots**: what bugs can slip past this direction?

## 5. Exit criteria

Produce a concise synthesis (`research/quint/findings.md`) recommending:
- Which code ↔ spec direction(s) Vergo should adopt as first-class building blocks,
- What reusable Go packages (`pkg/itf`, `pkg/mbt`, `pkg/trace`, `synctest` helpers) and Quint modules belong in Vergo,
- How the Lean + Quint evidence envelope and anti-vacuity gates should be designed before writing production framework code.
