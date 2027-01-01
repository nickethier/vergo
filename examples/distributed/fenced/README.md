# Fencing a delayed writer

A serialized issuer leases a resource to clients A and B. The resource
receives writes over a separate link. Its only authority check is the
token on each write. **An expired token can still act until a newer
token reaches the resource.** Issuing a new lease does not update the
resource remotely.

| Event | Issuer epoch | Resource fence | Result |
| --- | ---: | ---: | --- |
| A acquires, sends two copies of a write | 1 | 0 | Both packets wait |
| A's lease expires and B acquires | 2 | 0 | B knows token 2 |
| First copy from A arrives | 2 | 1 | Accepted |
| B writes | 2 | 2 | Accepted |
| Second copy from A arrives | 2 | 2 | Rejected |

[The boundary test](lease_test.go) exercises this sequence with a renewal,
crash and restart. Equal tokens allow multiple operations. Application
writes that require exactly-once effects need their own request identity.

## Reproduce

Use Go 1.26+, a race-capable toolchain, Lean from the repository's
`lean-toolchain`, Quint 0.35.0 and goint 0.4.0. Run from the repository root.

```sh
go build -o ./vergo ./cmd/vergo
VERGO_REQUIRE_QUINT=1 go test -race -count=1 ./examples/distributed/fenced/...
targets="fenced-next fenced-accept fenced-protocol fenced-conformance fenced-progress fenced-issuer fenced-recovery fenced-joint"
./vergo plan $targets
./vergo verify $targets
./vergo status $targets
./vergo explain fenced-conformance
```

The [manifest](../../../vergo.yaml) runs ten checks for these eight targets.
Use the same binary for verification and status. To run just the saved
cases without installing Quint, use
`go test -run '^Test(Fenced|Resource|Joint)Regression$' ./examples/distributed/fenced`.

## What each check covers

- **Pure decisions.** [Next and Accept](kernel/kernel.go) have Lean
  contracts on linux/amd64 and linux/386. Next saturates at the maximum
  uint64. The issuer refuses to grant when the successor equals the current
  epoch. Accept requires a nonzero token at least as large as the fence.
  The proofs cover translated functions. The links check package dependencies,
  leaving call sites and storage behavior to review and testing.
- **Protocol safety.** [The Quint model](verify/fenced.qnt) allows four
  packets in flight. A history observer records each grant's elapsed-time
  deadline and extends it once per epoch for a valid renewal. This history
  survives restart. The invariant checks the issuer against that history,
  flags grants before the previous deadline and checks every write decision.
  The resource must accept exactly the positive tokens at least as large as
  the largest token presented **before** the delivery. Rejecting an equal
  token and accepting an older token can both leave the fence unchanged.
  The observer checks the decision independently of the service. It also
  bounds token knowledge and packet identities. The bounded check covers five
  steps, enough to send a request,
  deliver it, deliver its grant, send a write and deliver it. The longer
  equal-token and stale-write schedules run in simulation and replay. Eight
  independent observations gate 100 samples of up to 64 steps with seed 42.
- **Issuer and resource.** The separate [issuer model](abstract/) combines
  issuance and receipt into one action. Its nine-step bound reaches two
  grants and a stale rejection. [Compare the schedules and costs](../../../docs/history/reports/deeper-schedules.md)
  before interpreting either depth. The issuer abstraction has no Go link.
- **Resource restart.** The [recovery model](verify/recovery.qnt) uses
  a single eight-step schedule. A passing `fenced-recovery` receipt requires
  safety through eight and a separate witness for
  `staleAfterRestart` at that bound. `TestRecoveryBMC` also checks that
  seven steps miss the goal. The [resource driver](recovery_test.go)
  starts with previously issued tokens 1 and 2. It exercises `Client.Write`
  and `Protect` through packet sockets, holding a duplicate of token 1 in
  flight while the resource accepts token 2. It closes and joins the
  resource, rolls back unsynced state and rebinds the resource address.
  The duplicate must be rejected. Generated and saved gates require this
  outcome separately. The model observes the packet queue, lifecycle,
  decision history and fence at the last completed write. It cannot
  establish durability of other records or behavior on other schedules.
- **Combined recovery.** The [joint model](verify/joint.qnt) starts with
  empty stores. Its [driver](joint_test.go) runs both clients, the issuer
  and the resource, simulating the [same 24-step history](verify/joint/restarts.itf.json)
  from generated and saved traces. A renews through tick 4. A duplicate
  of its write stays in flight across both restarts. After the issuer
  restarts, B must wait at tick 2, then acquire at tick 4. B's write sets
  fence 2. After the resource restarts it must reject A's duplicate.
  Independent gates require this outcome from each source. Both exercise
  one directed schedule, with no symbolic bound on the joint model.
- **Go execution.** [The driver](driver_test.go) runs four socket loops
  inside one synctest bubble. The issuer consults elapsed ticks, including
  downtime. Wall jumps change only its wall clock. The driver controls
  drops, duplicates, arbitrary delivery order and isolation of A from the
  resource. It decodes actual in-flight datagrams and compares every model
  variable after quiescence. [Coverage gates](campaign_test.go) distinguish
  generated schedules from historical regressions. Both groups must show
  an equal-token acceptance and a stale rejection. The gate looks up the
  delivered packet by ID in the prior state and checks its token against
  the prior fence, the change in write and rejection counts, and the
  resulting fence. A rejection count alone cannot establish staleness.
- **Causal safety.** [The recovery test](monitor_test.go) holds A's write
  behind a partition, restarts the issuer and delivers B's write first.
  The [observer](audit/) records one grant and one write per client, with
  local sequences, send and receive edges and an explicit recovery edge.
  The monitor checks all 21 legal orders of this nine-event log, with a
  cap of 64. Log completeness and the instrumentation are trusted. Reusing
  a client and token pair for another transmission would need a new ID.
- **Progress.** [The contention model](progress/) assumes both requests
  are already queued. Rotation must serve B within two grant decisions.
  A four-step bounded check and 20 sampled executions cover this model.
  The separate temporal diagnostic compares rotation with a biased scheduler
  under weak fairness of the scheduler. It issues no verification receipt.
  Neither progress check establishes liveness of the lossy Go service.

## Negative controls

[Model controls](model_test.go) constrain Quint's choices in temporary
copies of the protocol. Run them with
`VERGO_REQUIRE_QUINT=1 go test -run '^TestFencedModel$' ./examples/distributed/fenced`.
Each clean simulation must reach its specified outcome. The mutant must
refute `safe` at the final delivery with the expected ITF state. These
deterministic examples cover longer schedules than the bounded check.

| Model mutation | Counterexample |
| --- | --- |
| B bypasses the deadline after five idle ticks and issuer restart | A holds until tick 7 but B acquires at tick 5. |
| Grant eligibility uses wall time | B acquires at elapsed tick 0 after a three-tick wall jump. |
| A duplicate renewal extends the lease again after restart | At tick 2 the deadline moves to 6 while the observer retains 4. |
| Require a token strictly above the fence | The second write with token 1 is rejected at step 7. It cannot witness stale rejection. |
| Check expiry at the resource | Token 1 is rejected at tick 2 before a higher fence arrives. |
| Accept every write | The delayed token 1 lowers the fence from 2 to 1. |
| A stale write succeeds without lowering the fence | Both writes succeed even though token 1 arrives after token 2. |

The joint regression independently drops one sync at each process.
Full comparison checks each durable record after every action. A second
diagnostic replay excludes just those two records to identify the first
affected decision. The driver observes grant replies on the queue and
write outcomes from changes to the resource counters. No write response
packet is assumed.

| Missing sync | First durable mismatch | First affected decision |
| --- | --- | --- |
| Issuer renewal | Step 5 retains deadline 2 instead of 4 | Step 14 grants B at tick 2 |
| Resource write with token 2 | Step 21 retains fence 1 instead of 2 | Step 24 accepts A's delayed token 1 |

The following controls exercise the Go service, pure kernel and scheduler.

| Defect | Evidence that exposes it |
| --- | --- |
| Treat an unchanged fence as a duplicate operation | The [equal-token regression](verify/regressions/equal.itf.json) catches a false rejection at step 7. |
| Forget the resource fence | A write with token 2 after token 3 succeeds in the stale regression at step 45. The causal mutant also fails at resource event 2. |
| Lose the sync for token 2 at the resource | The [saved recovery case](verify/recovery/lost-sync.itf.json) restores fence 1 and accepts the delayed duplicate instead of rejecting it at step 8. |
| Omit the issuer sync | Crash loses epoch 1 at step 6. |
| Use wall time for expiry | A forward jump lets B reacquire before its lease expires at step 7. |
| Forget the renewal record | The repeated renewal extends the deadline from 5 to 7 at step 14. |
| Wrap the epoch | The Go boundary test and Lean successor proof fail. |
| Allow A to bypass B repeatedly | The bounded scheduler fails at step 3. The temporal check finds a grant and expiry loop. |

The [saved histories](verify/regressions/) include four raw Quint MBT
prefixes and a seven-step witness generated with Quint 0.35.0 from this
directory using `quint run --backend=rust --mbt --main=fenced --seed=42
--max-steps=7 --max-samples=50000 --observation=equalAccepted
--out-itf=equal.json verify/fenced.qnt`. Replay
runs the clean service and mutates a clock or storage adapter in isolation.
A driver error or an unrelated mismatch fails the test. Run
`VERGO="$PWD/vergo" sh examples/distributed/fenced/kernel/check-mutants.sh`
to run both pure mutants in a temporary module. Follow the
[progress instructions](progress/README.md) for the live temporal pair.

## Assumptions

[The service](lease.go) trusts peer addresses and token authenticity.
Only one issuer process runs at a time. Its monotonic clock survives a
process restart. Storage sync is successful and atomic. The full lease
record is persisted before publishing a grant. The full datagram model
crashes only the issuer. The separate resource schedule crashes only the
resource. The joint schedule restarts the two services in succession.
None of these campaigns explores a simultaneous failure of both.
The resource persists its high watermark with the operation. No torn
writes, disk errors, clock resets across host reboots, malicious nodes
or consensus protocol are modeled. A lease lasts two ticks and permits
one two-tick renewal. A retried acquisition arriving after expiry may
begin another epoch. Quint uses mathematical integers. The Go service
refuses lease and deadline overflow, and the diagnostic write counters
are assumed to stay within uint64 over these finite executions.
