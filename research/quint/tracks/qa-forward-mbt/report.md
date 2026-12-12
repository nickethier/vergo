# Q-A: Forward MBT (“Quint Connect for Go”)

Forward replay exposed **8 of 9** seeded mutants. All three clean fixtures passed their selected scenarios. The one miss was inside a mutex unlock/relock window that the serial driver could not control. These are targeted conformance witnesses, not coverage estimates or proofs.

## Scoring matrix

Times are measured wall times from one race-enabled run. **Simulation** is `quint run --backend=rust --mbt` and is shared across the variants replaying that path. **Replay** is `mbt.Replay` only, excluding cleanup outside replay and Quint startup. Apalache was not run. `Q/G` counts physical Quint/fixture-specific Go driver lines, including comments and blanks; sizes are shared within a fixture. Every row used a **wrapper only**, with zero fixture edits and no injected fixture clock.

| ID / variant | Outcome | Go invasiveness | Q/G lines | Simulation / replay (ms) | First mismatch and reproducer quality |
|---|---|---|---:|---:|---|
| C1 clean | `passed_clean` | wrapper only | 50/50 | 495.693 / 0.936 | — |
| C1-M1 `LockGapTOCTOU` | `mutant_missed` | wrapper only | 50/50 | shared / 0.722 | No overlap between reserve checks and recording; no witness. |
| C1-M2 `DoubleCommit` | `mutant_caught` | wrapper only | 50/50 | shared / 0.595 | Step 5 `commit`: `pending.a: unexpected 2`. Deterministic; one reserve and one commit suffice to see the stale entry. |
| C1-M3 `OverflowKernel` | `mutant_caught` | wrapper only | 50/50 | shared / 0.785 | Step 7 `overflow`: `ok: want false, got true`. Deterministic; a reserve of 2 with one unit of destination headroom suffices. |
| C2 clean | `passed_clean` | wrapper only | 32/216 | 498.355, 447.876, 489.540 / 0.911, 0.771, 0.558 | Cancel, drain, retry paths respectively. |
| C2-M1 `CancelLeak` | `mutant_caught` | wrapper only | 32/216 | shared / 101.013 | Step 2 `cancelSubmit`: canceled job accepted and completed after space opened. Reproduces with one held job, one buffered job, and an already-canceled submit. |
| C2-M2 `DropOnClose` | `mutant_caught` | wrapper only | 32/216 | shared / 0.611 | Step 2 `closeDrain`: `completed.queued: missing; want 1`. Callback and close gates pin the schedule. |
| C2-M3 `DuplicateOnRetry` | `mutant_caught` | wrapper only | 32/216 | shared / 0.603 | Step 2 `concurrentRetry`: `completed.retry: want 1, got 2`. The full-buffer gate lets both submitters reach their selects before either can publish acceptance. |
| C3 clean | `passed_clean` | wrapper only | 60/77 | 492.908, 450.059, 478.297, 525.346 / 0.727, 15.659, 0.342, 0.510 | Fencing, expiry, wrong-token renew, and release paths respectively. |
| C3-M1 `UnfencedWrite` | `mutant_caught` | wrapper only | 60/77 | shared / 0.655 | Step 6 `staleWrite`: `storeValue: want 21, got 7`. Deterministic without waiting for expiry: write with token 2, then with token 1. |
| C3-M2 `ZombieRenew` | `mutant_caught` | wrapper only | 60/77 | shared / 15.669, 0.327 | Step 2 `expiredRenew` and `wrongRenew`: `ok: want false, got true`. Two independent two-action witnesses; one uses the actual returned deadline. |
| C3-M3 `BlindRelease` | `mutant_caught` | wrapper only | 60/77 | shared / 0.510 | Step 4 `staleRelease`: `hasActive: want true, got false`. Deterministic: acquire, release, reacquire under the same owner, release with the old token. |

Shared Go: 147 lines ITF codec, 103 runner, 138 integration suite and Quint process wrapper, and 20 file header/import/pick-helper lines shared by C1/C3. Total: **142 Quint + 751 Go**. Eight simulations totaled **3.878 s**; eight typechecks totaled **3.520 s**. End-to-end `go test -v -race -count=1 ./...`: **8.968 s wall** (Go package: 8.568 s). `go vet ./...` was clean. Three additional race-enabled repeats of the queue scenarios and lease expiry/wrong-token scenarios passed (14.147 s package time).

## Reproduce

From `research/quint/tracks/qa-forward-mbt`, using Go 1.27.0 and Quint 0.35.0:

```sh
export PATH="/usr/local/go/bin:$HOME/.elan/bin:$PWD/../../node_modules/.bin:$PATH"
go test -v -race -count=1 ./...
# One targeted counterexample; an expected mismatch makes this control pass.
go test -v -race -count=1 -run '^TestWorkqueue$/^retry$/^mutant$' .
```

The suites generate fresh traces into `t.TempDir()`. They assert the exact action path, so a truncated trace cannot pass. The runner compares reset and every post-action snapshot, stopping on the first mismatch and printing the action, picks, and sorted field diffs. The test selectors regenerate rerunnable witnesses. No automatic shrinking or standalone Go reproducer is emitted; the short operation sequences above are manual reductions, not proven minima.

## Trust boundary and blind spots

- **C1:** Call-atomic serial replay never leaves a second goroutine inside the lock gap. Trying concurrent reserves without an internal gate would give a scheduler-dependent test, not a deterministic replay. The overflow mutant diverged at the reservation guard before reaching `MoveWrap`; this does not independently test or prove the arithmetic kernel.
- **C2:** A synchronous `Submit` on a full buffer would stop the replay before it could open space. The wrapper holds a real worker at the public callback, launches overlapping calls, and samples only at controlled boundaries. Its `context.Done` handshake relies on where this implementation evaluates its select operand; a behavior-preserving refactor could require a different handshake. Cancellation uses an already-canceled context, not arbitrary cancellation races. After a 100 ms probe, the driver opens space and checks the actual return and drain, so a scheduler delay alone is not classified as the mutant. Watchdogs bound the test, not the system's liveness. Quint does not choose the internal goroutine schedule or see transient states between boundaries.
- **C3:** The driver waits until `time.Until` the actual returned `ExpiresAt` is nonpositive before observing expiration. Other actions use hour-long TTLs. This avoids purposely straddling the deadline and needs no fake clock, but trusts the returned deadline and Go's monotonic time. It cannot efficiently explore sweeps of TTLs, exact boundary races, renew timing, or clock anomalies. Those need time control (for example `testing/synctest`) or a different conformance approach.
- **Scope:** The models use hand-selected, phase-guarded scenarios with fixed seed 1 and two bounded nondeterministic picks. Seeded negative controls show those paths are live; they do not establish whole-API or schedule coverage. Model correctness, correct action/pick mapping, SUT snapshot fidelity, and the wrapper's synchronization are trusted. The small codec accepts Quint's state records, exact integers, lists and string-keyed maps; it is not a full ITF implementation. `-race` checks the executions that actually ran, not general linearizability.

Reuse the codec and replay interface for call-atomic protocols. Keep clock and scheduler orchestration fixture-specific until a second case demonstrates a common abstraction. For arbitrary worker and timer interleavings, use quiescence/virtual time or native execution with trace validation rather than putting a scheduler into a generic step runner.
