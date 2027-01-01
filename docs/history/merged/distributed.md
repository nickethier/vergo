# Test distributed services
Historical, not current behavior.

Vergo can check a Go service against a Quint model. The model chooses the order of messages, failures and clock changes, and a Go test replays that order against your code. This is testing of finite executions, not a proof about every input. For proofs about Go functions, start with the [README](../../../README.md).

## Quint testing

Run `vergo setup -quint -lean=false -guide=false` to [install Quint](../../setup.md#the-quint-install)
for Vergo. Then run the [deadline example](../../../examples/models/deadline)
to reproduce a missed deadline, repair it and save the reviewed execution.
If you have a model already, [`vergo connect`](../../quint-testing.md#connect-your-own-model)
writes the Go test that runs it against your code.
In a trusted checkout, [`vergo inspect -target ID -test NAME`](../../quint-reference.md#inspect-a-campaign-before-verification)
runs the selected Go test to show MBT settings and linked model differences.
Use `vergo explain ID` to compare a model or test plan with its last run.

[Start with a small Go test](../../quint-testing.md) to model inputs, bind
typed handlers, require coverage and replay a failing execution. Run
`vergo plan --json` before verification to inspect the model bounds and
the relationships between targets. Use [regress add](../../quint-reference.md#promote-a-reviewed-regression)
to keep reviewed ITF cases. [Temporal diagnostics](temporal.md)
use TLC to investigate finite models and scheduling assumptions.

## Distributed services

Start with [Test code that sends messages](../../quint-messages.md). It connects a
client and a server through a network that loses and repeats messages. The
[payment example](../../../examples/distributed/payment/) does the same for Go's HTTP
client and server, with connections that break, and the
[gRPC example](../../../examples/distributed/grpc/) for gRPC.

The [durable outbox](../../../examples/distributed/outbox/) runs a coordinator and a
ledger worker in one Go test. The [Quint parts](../../../specs/) model unreliable
delivery, recovery and fencing, and `vergo model add` copies them into your module. Use [simnet](../../../pkg/simnet/) to schedule the
same faults in Go. For collected logs, [trace.MonitorFile](../../../pkg/trace/monitor.go)
orders events by local sequence and message dependencies and checks a
deterministic Quint monitor at every prefix. [Exhaustive mode](../../../pkg/trace/README.md)
checks all causal orders of a declared log within an explicit budget.

The [heartbeat example](../../../examples/distributed/probe/) runs a binary protocol
over `net.PacketConn`. Its [node clocks](../../../pkg/simclock/) let Quint choose
which happens first when a reply arrives at the exact read deadline.
The [stream experiment](../../../research/stream32c/) covers partial reads and
blocked writers separately.

The [raft example](../../../examples/distributed/raft/) tests code that Vergo's
authors did not write. It runs three servers of the hashicorp/raft library and
decides when each message arrives, is lost or comes late.

The [fenced lease](../../../examples/distributed/fenced/) shows when an expired
writer can still act. Follow the lease through issuer recovery, reorder
datagrams and check every causal order of a delayed write. The example
also compares two schedulers under the same fairness assumption.
[Deeper schedules](../reports/deeper-schedules.md) shows how a smaller issuer
model reaches stale rejection within nine steps and how to measure the
cost of exhaustive causal ordering. The issuer also requires [bounded
reachability witnesses](../../quint-reference.md#require-bounded-reachability)
for both grants and stale rejection at its nine-step safety bound.

The [external DNS pilot](../../../research/dns33d/) uses an unchanged Go DNS server
and an independent wire codec. The [TURN pilot](../../../research/turn34c/) races
replies against client deadlines and checks that retries reuse existing
allocations. Each pilot has its own Go module and verification manifest.

The repository's root manifest includes the five distributed examples in its own module. Full self-verification
requires Quint 0.35.0 and Java 21 in addition to Go and Lean. `vergo setup -quint`
installs Lean, Quint and Quint's evaluator. Java is for the bounded checks and
temporal checks, and you install it yourself. Quint downloads Apalache at the
first bounded check. To run just the existing Lean targets,
use `vergo verify evaluator-bool matrix`.
