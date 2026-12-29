# Can a client wait forever?

B keeps one request queued. A competes at every opportunity. After each
grant to A, the scheduler must expire that lease before granting again.
The model stops when B receives its first lease. It abstracts delivery,
crashes, renewals, fencing tokens and elapsed time. It assumes the issuer
already sees both requests. The Go datagram service makes no such queueing
or fairness guarantee.

## Detect a missed deadline

[The bounded model](contention.qnt) attaches a [response window](../../../../specs/response.qnt)
to the actions in [the scheduler](handoff.qnt). Only grant decisions
count. Expiration preserves B's remaining budget. Rotation lets A go first
at most once. The mutant removes this restriction.

Run from the repository root with Quint 0.35.0 available.

```sh
VERGO_REQUIRE_QUINT=1 go test -race -count=1 -v -run TestLeaseContention ./examples/distributed/fenced/progress
```

The test requires witnesses for B waiting, A holding a lease, the final
opportunity after expiry and the handoff to B. It checks that the mutant
violates the two-decision bound at step three. A grant to A, an expiration
and another grant to A leave B waiting with zero decisions left. This
finite prefix alone cannot establish starvation.

## Check an infinite cycle

Both scheduler variants assume weak fairness of the whole scheduler on
the same state variables. Continuously enabled work must make progress.
Assuming fairness of a particular grant could hide the defect. The
[experimental TLC diagnostic](../../../../pkg/shared/quint/temporal.md)
checks whether B eventually receives a grant. It issues no receipt.

With Java 21 available, run this separately from other Apalache jobs
using the same server port.

```sh
go build -o ./vergo ./cmd/vergo
VERGO_TLC_CLI="$PWD/vergo" go test -race -count=1 -v -run TestLeaseProgressTLC ./examples/distributed/fenced/progress
```

Both searches visit five states. TLC finds no violation for rotation.
For the biased scheduler, state 2 grants A, state 3 expires A's lease
and the next grant returns to state 2. The loop keeps taking scheduler
steps without serving B. The opt-in test checks the formula, verdict,
action sequence and loop target. To inspect the raw counterexample run
the following command and expect exit code 1.

```sh
./vergo temporal -spec examples/distributed/fenced/progress/handoff.qnt -step biased -property starved --json
```
