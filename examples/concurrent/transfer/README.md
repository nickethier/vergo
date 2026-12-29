# Transfer: three layers of verification

A two-phase ledger moves funds from pool A to pool B: `Reserve` sets an amount aside, then `Commit` moves it or `Abort` releases it. Ids are single use, and settling twice is a no-op. Each layer proves what the others cannot.

| Layer | Tool | Claim | Source |
|---|---|---|---|
| 1. Kernel | Lean via `vergo check` | `Move` is exact for every `uint64`, including overflow | [transfer.go](transfer.go), [Move.proof.lean](verify/Move.proof.lean) |
| 2. Protocol | Quint via `vergo model` | Reserve/commit/abort conserves funds and commits once | [ledger.qnt](verify/ledger.qnt) |
| 3. Implementation | `pkg/mbt` and `pkg/trace` | The mutex-protected `Ledger` refines the protocol, serially and under real goroutines | [transfer_mbt_test.go](transfer_mbt_test.go), [transfer_trace_test.go](transfer_trace_test.go), [ledger_trace.qnt](verify/ledger_trace.qnt) |

Run from the repository root with Go, Lean, Quint and Java (for Apalache) on `PATH`.

## Layer 1: prove the kernel

```sh
go run ./cmd/vergo check -profile move -pkg ./examples/concurrent/transfer -func Move \
  -proof examples/concurrent/transfer/verify/Move.proof.lean     # "status": "model_proved"
go run ./cmd/vergo check -profile move -pkg ./examples/concurrent/transfer -func MoveWrap \
  -proof examples/concurrent/transfer/verify/Move.proof.lean     # fails
```

`MoveWrap` drops the destination overflow guard. The proof's overflow case is left with the goal `False`: with `B` near 2⁶⁴ the kernel wraps `B` and no longer preserves the sum.

## Layer 2: check the protocol

```sh
go run ./cmd/vergo model sim -spec examples/concurrent/transfer/verify/ledger.qnt -invariant safe \
  -observe committedTransfer,abortedReservation,idempotentRetry,fullUtilization
go run ./cmd/vergo model verify -spec examples/concurrent/transfer/verify/ledger.qnt -invariant safe -max-steps 4
```

`safe` states conservation, non-negative balances, `reserved <= poolA`, and that each committed reservation moved its amount exactly once. The observations make `sim` fail with `vacuous_spec` if the random walk never commits, aborts, retries, or fully reserves A. The model keeps balances far below 2⁶⁴, so it assumes the kernel is correct. Layer 1 discharges that assumption.

## Layer 3: check the Go code against the model

```sh
VERGO_REQUIRE_QUINT=1 go test -race -count=1 ./examples/concurrent/transfer/...
```

- `TestTransferMBT` replays 60 model traces serially, each in a `testing/synctest` bubble, with coverage gates for commits, aborts and idempotent retries.
- `TestTransferLinearizability` records real goroutines with `trace.Recorder` and asks Quint whether some ordering of the overlapping calls satisfies [ledger_trace.qnt](verify/ledger_trace.qnt).

## Which layer catches which defect

Each defect in `transfer.go` is invisible to at least one layer.

| Defect | Lean | Serial MBT | Trace on real goroutines |
|---|---|---|---|
| `DefectOverflowKernel` (`MoveWrap`, no destination check) | **caught** (proof fails) | missed | missed |
| `DefectDoubleCommit` (retry debits A again) | n/a (not in the kernel) | **caught** (`mismatch`) | **caught** (`refuted`, via the `Balances` read) |
| `DefectLockGapTOCTOU` (lock released between check and record) | n/a | missed (`conformance_passed`) | **caught** (`refuted`) |

The overflow row holds because model balances never come near 2⁶⁴. The TOCTOU row holds because serial calls never overlap. Both misses are asserted in `TestTransferMBTNegativeControls`. `TestTransferTraceNegativeControls` asserts the trace catches. All negative controls skip without Quint unless `VERGO_REQUIRE_QUINT=1`.

## Tying the layers together

```yaml
version: 1
targets:
  - name: transfer-kernel
    engine: lean
    package: ./examples/concurrent/transfer
    func: Move
    profile: move
    proof: examples/concurrent/transfer/verify/Move.proof.lean
  - name: transfer-protocol
    engine: quint
    spec: examples/concurrent/transfer/verify/ledger.qnt
    module: ledger
    invariant: safe
    observations: [committedTransfer, abortedReservation, idempotentRetry, fullUtilization]
    mode: both
    bmc_max_steps: 4
  - name: transfer-conformance
    engine: go-conformance
    package: ./examples/concurrent/transfer
    tests: [TestTransferMBT, TestTransferLinearizability]
    links: [transfer-kernel, transfer-protocol]
```

`vergo verify` runs all three. Editing `ledger.qnt` marks `transfer-conformance` as `linked_target_unverified` until the protocol is re-verified, so Go evidence is never reported against a spec that has changed.
