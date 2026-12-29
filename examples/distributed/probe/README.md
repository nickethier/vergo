# Heartbeats at the deadline

A client and an echo server run in separate goroutines in one
`testing/synctest` bubble. [The services](probe.go) use ordinary
`net.PacketConn` sockets and an injected `now` function. The
[driver](probe_mbt_test.go) supplies [datagram sockets](../../../pkg/simnet/)
and [node clocks](../../../pkg/simclock/). Neither service imports Vergo.

## Run it

Start in the root of the checkout. The examples are a Go module of their own.

```sh
go build -o examples/distributed/vergo ./cmd/vergo
cd examples/distributed
./vergo plan probe-protocol probe-conformance
./vergo verify probe-protocol probe-conformance
./vergo status probe-protocol probe-conformance --json --full
VERGO_REQUIRE_QUINT=1 go test -race -count=1 ./probe
```

Use Quint 0.35.0 with its Rust evaluator. The simulation and conformance
targets each use seed 42, 80 traces and a maximum of 36 steps. Simulation
checks the invariant and requires witnesses of a response, a timeout, a
late reply and an exact tie. The Go campaign separately checks generated
coverage and a historical case. These are sampled model and conformance
results. Neither establishes eventual delivery.

The saved case and malformed packet checks also run without Quint.

```sh
./vergo replay -target probe-conformance probe/verify/regressions/late.itf.json
go test -race -count=1 -run 'TestProbeRegression|TestMalformedPackets' ./probe
```

## What happens at a tie?

Every request carries a four-byte, big-endian sequence number. Replies
echo the number and append a signed eight-byte Unix timestamp. Each
matching reply or timeout starts a new sequence with a two-second deadline.
A stale reply cannot satisfy that request or extend its deadline.

One model tick advances the client by two seconds and the server by one.
Pausing the client freezes its elapsed time. A wall jump moves the server's
clock by three seconds in either direction. This deliberately exaggerated
skew makes the two clock domains easy to distinguish.

| Model action | Effect on the services |
| --- | --- |
| `tick` | A deadline can become eligible. The blocked read continues to wait. |
| `deliver(id)` first | The blocked client receives its matching response. Its next read replaces the old deadline. |
| `fire` first | The client observes a timeout and sends another request. The old reply will be ignored. |
| `crash`, `restart` | The server loses its socket, clock and local queue. A new instance binds the same name with a fresh clock. In-flight datagrams survive. |

The two tie gates require a matching reply, a reachable link, an elapsed
time exactly equal to the deadline and room for the timeout action to send
a replacement. The model bounds traffic at four packets. It can also lose,
duplicate, partition and reorder packets. The network library itself has
unbounded queues.

## Checks and limits

The driver compares every model variable at each quiescent cut. It decodes
the bytes in flight and queries the actual armed deadline. The recovery
gate requires the restarted server to respond. `TestRepeatSeed` regenerates
eight schedules twice and compares inputs, packet bytes and observations.
The driver orders competing actions explicitly and lets each handler settle
before choosing another. Arbitrary Go scheduling and OS socket behavior
remain outside this check.

The [saved execution](verify/regressions/late.itf.json) contains the first
ten steps of generated trace 47. It times out sequence 1, duplicates its
delayed response and delivers the copy at step eight. The negative control
misattributes that reply to sequence 2. MBT detects the mismatch at step
eight and closes both sockets, joins both services and releases the clocks
even though two actions remain. A separate test injects malformed, oversized
and wrong-peer datagrams before continuing with a valid exchange.
