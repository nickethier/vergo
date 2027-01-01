# A durable outbox for one transfer

A coordinator records a pending transfer before sending it. A worker moves
one unit from A to B and persists both balances and the deduplication marker
in one atomic snapshot before acknowledging. If the acknowledgment is lost,
a retry elicits another acknowledgment without moving another unit. The slot
itself identifies the single logical transfer. Each packet has a distinct
transmission ID so the scheduler can deliver copies out of order.

## Run from the repository root

Use the Go version in `go.mod`, Lean from `lean-toolchain`, Quint 0.35 and
goint 0.4.0. Run both CLI commands with the same built binary.

```sh
go install ./cmd/vergo
vergo plan outbox-protocol outbox-conformance
vergo verify
vergo status
vergo replay -target outbox-conformance -test TestOutboxMBT examples/distributed/outbox/verify/regressions/recovery.itf.json
VERGO_REQUIRE_QUINT=1 go test -race -count=1 -v ./examples/distributed/outbox
```

Without Quint, `go test -run TestOutboxRegression ./examples/distributed/outbox`
still checks the saved schedule and mutants. For a local measurement of one
bubble per 11-step replay, run `go test -count=1 -v -run TestOutboxReplayTiming ./examples/distributed/outbox`.
This includes node startup, comparisons and teardown. It excludes parsing
and trace generation.

See the [Quint testing guide](../../../docs/quint-testing.md) for typed
action binding, generated and saved coverage gates, and failure reduction.
The manifest uses `implements` to match the generated model and `uses_kernel`
to check the package dependency. Review the call to Move separately.

## What the linked targets establish

| Target | Scope |
| --- | --- |
| `outbox-kernel` | Lean proves [Move](../../concurrent/transfer/transfer.go) handles every pair of uint64 balances and amount, including overflow. This proof applies to the arithmetic kernel only. |
| `outbox-protocol` | [Quint](verify/outbox.qnt) checks conservation, at-most-once effect, acknowledgments backed by durable state and conditional progress. A bounded check covers every run of seven steps. Separate simulations require completion, restart and completion, duplicate processing, isolation during a pending transfer and four deliveries without a drop or duplication. |
| `outbox-conformance` | [Forward MBT](outbox_mbt_test.go) compares the two services with the model after every step. [Reverse monitoring](outbox_monitor_test.go) checks a lost-acknowledgment execution through a [Quint monitor](verify/monitor.qnt). Both checks cover observed executions. |

The model permits at most three packets in flight. Four deliveries without
an intervening drop or duplication must include an acknowledgment, since
every request delivery replaces a request with an acknowledgment. This
conditional bound needs enough steps to submit and deliver the packets.
A schedule can permanently prevent delivery by dropping messages, keeping
a node down or maintaining a partition. There is no general liveness claim.

The model injects retry ticks explicitly. The MBT driver uses a shared
`testing/synctest` bubble with one goroutine per running node, no real sockets
and no wall-clock deadlines. It lets each handler finish before the next
action. On crash it joins the old instance and discards unsynced writes.
A restart opens a fresh inbox over the surviving store. Packets remain in
flight across crashes and partitions. This model excludes torn writes,
failed storage operations, mid-handler crashes and malicious packets.

The monitor collects a separate sequence for each node and uses matching
send and receive IDs to merge the logs. The clean test expects four coordinator
events and five worker events. It checks every legal ordering with a budget
of 128 orders. Missing participants, truncated logs and unfinished exploration
cannot pass. The worker checks depend on local
apply and send order, and completion depends on the coordinator's local
acknowledgment and completion order. Concurrent unrelated events can change
places without changing the verdict.

## Negative controls

The [saved trace](verify/regressions/recovery.itf.json) is the first 11
steps of sample 225 from a 300-trace Quint run with seed 42 and a 28-step
limit. A retry crosses a partition, the acknowledgment arrives while the
worker is down, then the recovered worker receives the retry.

| Defect | Expected result |
| --- | --- |
| `LostRetry` | MBT misses an expected outgoing request on the retry tick. |
| `PrematureCompletion` | MBT sees completion as soon as the coordinator submits. |
| `MissingSync` | MBT sees stale durable balances and the monitor rejects an acknowledgment without durable application. |
| `DoubleApply` | MBT sees a second debit after restart and the monitor rejects a second application on retry. |
| `OverflowKernel` | The replay passes because only three units exist. The [transfer example](../../concurrent/transfer/README.md) explains why replacing Move with MoveWrap breaks the arithmetic proof. |
