# Stateful UDP adoption with TURN
Historical, not current behavior.

Two clients issue overlapping authenticated Allocate requests to an unchanged
[Pion TURN v4.1.4 server](https://github.com/pion/turn/tree/v4.1.4).
The experiment asks whether a reply can lose a race with its deadline
without causing a second allocation. It also separates a client's final
timeout from server state. A server can still hold an allocation for a
client that gave up.

## Run

Start in the repository root with Go 1.26+ and Quint 0.35.0. This is a
separate module with a local replace for Vergo. The root manifest and
root Go test pattern exclude both external UDP pilots.

```sh
go build -o ./vergo ./cmd/vergo
cd research/turn34c
go mod download
VERGO_REQUIRE_QUINT=1 go test -race -count=1 ./...
../../vergo verify
../../vergo status
../../vergo explain turn-go
go test -race -v -count=100 -run '^TestTURNReplay$' .
```

With dependencies cached, the wire tests and both saved schedules also
run offline. Only the generated campaign needs Quint.

## A deadline tie, two outcomes

The [client](../../../../research/turn34c/driver_test.go) uses a separate socket and goroutine per
transaction. Setup handles two 401 challenges, consuming network IDs 1–4.
The server chooses opaque nonces. The model starts after setup and compares
decoded messages. Retries reuse the authenticated bytes and transaction ID.
The [wire adapter](../../../../research/turn34c/wire_test.go) uses the same Pion STUN library as the
server. It checks the response type, integrity, transaction, mapped address,
relay and lifetime. The model makes independent predictions about allocation
and client outcomes. This pilot cannot expose all shared codec defects.

Both [saved histories](../../../../research/turn34c/verify/regressions/) start clients 1 and 2, deliver
request 5 and advance one tick. Now reply 7 is pending and both clients'
read timers are eligible. Advancing simclock never chooses the winner.

| Step 5 | Observable effect |
| --- | --- |
| Deliver 7 | Client 1 completes and cancels its deadline. Both clients eventually succeed. |
| Fire client 1's deadline | The blocked read times out. Client 1 sends retry 8 and arms another deadline. At step 6 the server processes the retry and reuses the relay. Client 2 eventually times out despite its allocation. |

The faulty client skips the retry. The saved timeout schedule must detect
one attempt instead of two at step 5 and still close the other client's
blocked read. The saved ITFs came from Quint's Rust MBT backend at seed 43,
depth 16, 300 samples and 300 traces, indices 270 and 284.

[Quint](../../../../research/turn34c/verify/pilot.qnt) schedules individual request and reply deliveries,
loss, ticks and explicit timer firings. It stutters only after both clients
finish and the network drains. [Campaign gates](../../../../research/turn34c/campaign_test.go) require
both tie outcomes and delivery of a repeated request after allocation in
generated and saved cases separately. Each snapshot checks observed
allocation callbacks against the server's live count, relay sockets and
pending response addresses.

## Measurements and limits

- Upstream changes were zero lines. Physical Go line counts including
  comments, blanks and tests were 400 for the server and driver, 187 for
  the codec and 85 for campaign and replay. The [DNS baseline](../../../../research/dns33d/)
  used 172 adapter lines and 113 independent codec lines. TURN also needed
  address conversion, a relay generator, challenge setup and client workers.
- With seed 42, 50 generated schedules and two saved cases gave 52 unique
  executions. In generated runs, 17 witnessed a reply win, 17 a timeout win
  and 15 a cached allocation. These categories can overlap.
- One Linux race-enabled measurement repeated each case 100 times. Median
  times for replay including startup and cleanup were 5.40 ms for reply
  first, 9.31 ms for timeout first and 3.31 ms for the five-step fault.
  These local measurements are not throughput estimates or CI thresholds.
- At quiescent cuts the schedules peaked at four, five and four blocked
  reads respectively, including server and relay workers. Each peaked at
  two armed client deadlines. All 300 runs completed cleanup. The driver
  waits for asynchronous server shutdown, checks zero allocations and
  retired relay and listener sockets, closes clients, joins their workers
  and checks observed deadlines are disarmed before closing the clock.

Only client read deadlines use explicit virtual ticks. Pion retains native
allocation timers inside the synctest bubble. The pilot never advances
native time to the 600-second allocation expiry. The server serializes
request handling. No real sockets, TCP, relay traffic, expiry or durable
TURN recovery are covered. Evidence is simulation and sampled Go
conformance. The [fenced lease history](../../../../examples/distributed/fenced/)
checks durable issuer and resource restart separately.
