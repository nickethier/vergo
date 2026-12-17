# Concurrent model-based examples

Two small concurrent Go components checked against Quint protocol models.
Each test replays traces generated from the model against the real code, using
real goroutines, channels, contexts and `time.Now()` inside `testing/synctest`.

| Example | Protocol | Defects the tests must catch |
| --- | --- | --- |
| `lease/` | TTL lease with fencing tokens | `DefectUnfencedWrite`, `DefectZombieRenew`, `DefectBlindRelease` |
| `workqueue/` | Bounded worker pool with dedup, cancelable submit, draining `Close` | `DefectCancelLeak`, `DefectDropOnClose`, `DefectDuplicateOnRetry` |

## Run the tests

```sh
go test -race ./examples/concurrent/...
```

Without Quint, the generated-trace tests skip. `lease`'s `TestLeaseRegressionReplay` still runs,
because it replays the saved `lease/verify/regressions/stale_write.itf.json`.
Fail instead of skipping:

```sh
VERGO_REQUIRE_QUINT=1 go test -race -count=1 ./examples/concurrent/...
```

The negative-control tests run each defect variant through `mbt.Execute` and require
`Status == "mismatch"`. `TestLeaseNegativeControls` also requires an impossible coverage gate
to report `coverage_insufficient`. The `Require` gates in `TestLeaseMBT` and `TestWorkqueueMBT`
fail the run if the generated traces never reach expired leases, stale writes, blocked or
canceled submits, close with queued keys, or retries.

## Check the models

Simulate with the safety invariant and require every observation to be reached:

```sh
go run ./cmd/vergo model sim -spec examples/concurrent/lease/verify/lease.qnt \
  -invariant safe -max-steps 30 \
  -observe leaseExpired,tokenReissued,multiTokenWrites,staleWriteRejected

go run ./cmd/vergo model sim -spec examples/concurrent/workqueue/verify/workqueue.qnt \
  -invariant safe -max-steps 30 \
  -observe blockedSubmit,canceledBlockedSubmit,closeWithQueued,retried,drainedClose
```

Bounded symbolic check with Apalache:

```sh
go run ./cmd/vergo model verify -spec examples/concurrent/lease/verify/lease.qnt \
  -invariant safe -max-steps 4

go run ./cmd/vergo model verify -spec examples/concurrent/workqueue/verify/workqueue.qnt \
  -invariant safe -max-steps 4
```

Both are bounded checks, not unbounded proofs, and neither checks the Go code.
The Go conformance check is the MBT test.

## Keep the Go and model constants in sync

`lease_mbt_test.go` repeats the model's `TTL` and `queue_mbt_test.go` repeats `WORKERS`,
`CAPACITY` and the key names. Change them together or every trace will mismatch.
