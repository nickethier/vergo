# Q-C: Quint ITF replay inside `testing/synctest`

**Result:** All six required mutants diverged from the model. The frozen fixtures needed no edits, clock injection, or mocked goroutines. The lease trace advanced two virtual seconds in under 0.3 ms of measured replay wall time per variant. The queue retry defect was invisible when serialized, but reproducible when two submissions overlapped on a full queue.

## Scoring rubric

Measured on Go 1.27.0 linux/amd64 and Quint 0.35.0, from one `go test -v -race -count=1 ./...` run. Simulation is subprocess wall time, including CLI startup and ITF output, followed by the Rust engine's reported simulation time in parentheses. Each generated trace was shared by its listed variants. Apalache was not run for any row. Replay includes the bubble and cleanup, not trace generation or race-detector process shutdown. Sizes are physical lines; C2/C3 share **208 Go lines** (106 ITF/replay + 102 test orchestration), counted once for the track.

| Fixture / variant | Outcome | Go invasiveness | Quint + Go driver LOC (plus shared) | Simulation / replay | Counterexample quality |
|---|---|---|---|---|---|
| C3 clean | `passed_clean` | Zero SUT edits; public API only | 59 + 77 | 558 ms (17 ms) / 296 µs | All eight actions matched, including expiry at the boundary. |
| C3-M1 `MutantUnfencedWrite` | `mutant_caught` | Same | 59 + 77 | same / 96 µs | Step 6 `staleWrite`: token 1 returned success and overwrote value 22 with 11 after token 2 wrote. |
| C3-M2 `MutantZombieRenew` | `mutant_caught` | Same | 59 + 77 | same / 100 µs | Step 3 `expiredRenew`: expired token 1 revived at t=2 and returned expiry t=4. |
| C3-M3 `MutantBlindRelease` | `mutant_caught` | Same | 59 + 77 | same / 86 µs | Step 8 `staleRelease`: token 1 cleared active token 2. |
| C2 clean | `passed_clean` | Zero SUT edits; wrapper only (existing `process` callback) | 50 + 149 | cancel 440 ms (14 ms), drain 431 ms (15 ms), serial 497 ms (13 ms), overlap 454 ms (15 ms) / 365, 254, 246, 312 µs respectively | All four traces matched. |
| C2-M1 `MutantCancelLeak` | `mutant_caught` | Same | 50 + 149 | cancel / 410 µs | Step 4 `cancel:c`: `Submit` remained pending rather than returning `context.Canceled`; then returned `ErrClosed` at step 5. |
| C2-M2 `MutantDropOnClose` | `mutant_caught` | Same | 50 + 149 | drain / 210 µs | Step 4 `finish:a`: `Close` returned early and `b` never ran. Final completed jobs `a` vs `ab`. |
| C2-M3 `MutantDuplicateOnRetry`, serial | `mutant_missed` | Same | 50 + 149 | serial / 125 µs | No divergence; retry after acceptance correctly returned duplicate even in the mutant. |
| C2-M3 `MutantDuplicateOnRetry`, overlap | `mutant_caught` | Same | 50 + 149 | overlap / 215 µs | Step 4 `retry:r`: second submit blocked instead of returning duplicate. Step 8 confirmed two completions (`abrr` vs `abr`). |
| C1 clean, batched Go-only probe | `passed_clean` | Zero SUT edits; public API only | 0 + 47 (no shared code) | none / 3.23 ms for 256 trials | No over-reservation in 256 trials. |
| C1-M1 `MutantLockGapTOCTOU`, serial Go-only probe | `mutant_missed` | Same | 0 + 47 | none / 2.39 ms for 256 trials | No over-reservation in 256 trials. |
| C1-M1 `MutantLockGapTOCTOU`, batched Go-only probe | `flaky` | Same | 0 + 47 | none / 2.09 ms for 256 trials | 241/256 over-reservations; intermediate scheduling is not reproducible from the test inputs. The sampling subtest logs rather than asserts the hit rate. |

C1-M2 and C1-M3 were out of scope. For C2/C3 the first mismatch gives a deterministic reproducing **prefix** with current fixtures and toolchain. The harness prints the action, step, actual and expected snapshots, and continues to show downstream effects. The prefixes are not automatically minimized, and the fixed seed fixes the Quint trace, not the Go scheduler. An expected mutant mismatch is a passing negative-control subtest, not SUT conformance.

## What quiescence buys, and what it misses

- **Virtual time works through unchanged code.** `time.Sleep(2*time.Second)` runs inside the bubble; the fixture's own `time.Now()` reaches exact expiry, with no real sleep. The driver checks visible state, return values, token and expiry. The model covers one owner, selected TTLs, and stale credentials, not all lease cases.
- **Quiescent is not done.** The held worker and a send on a full bubble-owned channel are durably blocked. `Wait()` returns even if a canceled `Submit` is still pending. The comparison, not a framework panic, catches `CancelLeak`. `Close` releases the blocked submit and cleanup releases the worker; there is no test of automatic deadlock failure in this reproducer. A bubble that cannot exit because its goroutines are durably deadlocked is a different condition from this recoverable stuck call.
- **Preserve overlap across checkpoints.** In the overlap trace the first `Submit(r)` cannot reach acceptance because the worker and buffer are occupied. A second `Submit(r)` enters while the first is still blocked: clean reserved the ID and rejects it, the mutant did not. Releasing worker permits shows duplicate execution without guessing when `runtime.Gosched()` runs. `Wait()` merely makes these checkpoints observable; it does not detect deduplication failures by itself.
- **No control over non-blocking interleavings.** Serializing the C1 reservations hid the lock gap. Starting both before `Wait()` exposed it often, but `Wait()` cannot stop execution between the check and the write. Native race detection helps with data races on executed paths but does not guarantee detection of these mutex-protected logical races. Use explicit public blocking boundaries where available, and supplement with native stress/trace validation where not.

## Trust boundary and reproduction

The runner checks the Rust ITF MBT action tag, known command label, trace length, and each quiescent projection. It trusts the Quint transition model, the queue's four authored expectation tables, the driver projection, the supplied worker gates, and Go's in-bubble synchronization/time semantics. `--mbt` here produces **targeted scripted traces**, not broad randomized coverage or a proof; each scenario has one enabled next row. No intermediate linearization history, all-schedules claim, network or external I/O behavior, real parallel timing, or general liveness guarantee follows. Prefer this hybrid for clocks and public channel/cancellation boundaries, not as a replacement for an interleaving explorer.

Run from `research/quint/tracks/qc-synctest-hybrid/`:

```sh
export PATH="/usr/local/go/bin:$HOME/.elan/bin:$PWD/../../node_modules/.bin:$PATH"
quint typecheck lease.qnt
quint typecheck queue.qnt
go vet ./...
go test -v -race -count=1 ./...
# Reproduce one mismatch without replaying the other scenarios:
go test -v -race -count=1 -run '^TestQueue/overlap/MutantDuplicateOnRetry$' ./...
```

The full race run passed (`ok … 3.413s`). Each `quint run --backend=rust --mbt` writes one ITF file into `t.TempDir()`; no traces need to be checked in.
