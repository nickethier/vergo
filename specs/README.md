# Parts for a Quint model of a distributed service

These modules model what goes wrong between servers. List them with
`vergo model add`, and copy one beside your model with
`vergo model add network -dir DIR`. The guide
[Test code that sends messages](../docs/quint-messages.md) uses `network.qnt` in
a small example.

| Module | What it models | The same in a Go test |
| --- | --- | --- |
| [network.qnt](network.qnt) | Single messages that arrive late, twice, out of order or never, and links that break | [`simnet.Router` or `simnet.Network`](../pkg/simnet/) |
| [stream.qnt](stream.qnt) | Connections, as HTTP uses them, that break or stay silent at the wrong moment | [`simnet.Streams`](../pkg/simnet/#connections) |
| [recovery.qnt](recovery.qnt) | A server that crashes and loses what it had not saved | [`simnet.Store`](../pkg/simnet/) |
| [fencing.qnt](fencing.qnt) | A lease that expires, with a token that lets storage refuse an old holder | |
| [response.qnt](response.qnt) | A deadline that counts steps, for a request that must get an answer | |

`kit.qnt` and `service.qnt` only test these five.

## Use them in a model

Import just the modules used by your protocol. They define pure transitions
so the importing spec controls action names, nondeterministic choices and
the variables compared with Go. See [the outbox](../examples/distributed/outbox/verify/outbox.qnt)
for an example.

- `network.qnt` models a set of packets. Use a fresh transmission ID for
  every send or duplicate. Keep the logical request ID inside the body.
  Choose the ID from packets whose destination is up and whose link is
  reachable for delivery. Allow drops even while partitioned. Both actions
  remove the chosen packet. Any eligible packet can go first.
- `stream.qnt` models one connection with the messages on their way in each
  direction. Keep a map from connection numbers to streams, and guard each
  arrival with the length of its list. The Go side delivers everything written
  so far, so let the client wait for an answer before it sends more.
- `recovery.qnt` models a single atomic store per node. A crash discards
  all writes since the last sync. Disable all local actions while down.
  For crash-stop, omit restart entirely. For recovery, enable restart only
  while down. Model separate sync boundaries with separate stores.
- `fencing.qnt` assumes one serialized issuer and monotonic issuer time.
  Guard grant with `canGrant`. Persist the issuer epoch and the resource's
  highest accepted token across crashes. A token comparison alone cannot
  detect expiry, prevent retries within one epoch or authenticate the holder.

Use guards in `all` and choose from eligible sets. Selecting from every
node or packet and then stuttering on an impossible operation consumes the
trace budget. Put independent observations and MBT coverage gates on the
schedules that matter.

## Why explicit actions

We compared Quint 0.35.0 ITF output from [Choreo's two-phase commit example](https://github.com/quint-co/choreo/blob/000cf4eed315187dc6f216a148781cff7dde6521/examples/two_phase_commit/two_phase_commit.qnt)
and a four-ID queue. Both preserved `mbt::nondetPicks`. On the first step,
Choreo reported `step`, `v = Some("c")` and a nested `transition` containing
broadcast effects and the coordinator's aborted post-state. This is useful
for reasoning about local transitions. A Go driver would have to infer which
input triggered that outcome. The plain model reported `deliver` and
`mid = Some(3)`, which the driver can pass directly to the router. This
keeps the expected post-state independent from the input sent to Go.

To reproduce, run each file with
`quint run --backend=rust --mbt --seed=42 --max-samples=1 --max-steps=4 --out-itf=sample.itf.json FILE`.
Use the linked file in a checkout of Choreo for its relative imports. The
plain input was

```quint
module plain {
  var ids: Set[int]
  action init = ids' = Set(1, 2, 3, 4)
  action deliver = {
    nondet mid = ids.oneOf()
    ids' = ids.exclude(Set(mid))
  }
  action step = any { deliver }
}
```

## Helper checks

Run `VERGO_REQUIRE_QUINT=1 go test ./specs`. The small `kit.qnt` harness
requires a witness where the duplicate goes first. Its invariant checks
packet identity and payload, plus concrete partition, crash and fencing
cases. Check it to depth three with
`quint verify --backend=apalache --invariant=safe --max-steps=3 specs/kit.qnt`.
These are bounded checks of the harness.

## Bounded response

Use [response.qnt](response.qnt) to check a deadline measured in eligible
decisions. In [service.qnt](service.qnt) a submitted request must be served
within its next two scheduling decisions. A server outage and recovery
leave the remaining budget intact. A scheduler that defers the request
spends one decision. An answer on the last decision succeeds.

1. Import `response as rsp from "./response"` and keep a separate
   `rsp::Window` per logical request. Initialize it with `rsp::idle(2)`.
   The bound must be positive.
2. On submission set `window' = rsp::trigger(window)`. A retry of the
   same request cannot restart the deadline. If a retry also consumes a
   decision, apply `advance` to that pending window.
3. For subsequent transitions set
   `window' = rsp::advance(window, eligible, answered)`. Derive both
   arguments from the protocol. Include every eligible opportunity, even
   a decision to process other work. Match an answer to its own request.
4. Include `rsp::safe(window)` in the invariant. A late answer cannot
   erase an expired deadline. Keep the monitor out of action guards so
   a deadline violation remains reachable.

The bound counts decisions after the trigger. It makes no promise about
wall time or whether the server will run again. A trace ending before
the deadline may still have pending work. Use independent observations
for submission, recovery with a pending deadline and completion after
recovery. Check corresponding Go coverage separately when adapting to MBT.

Run `VERGO_REQUIRE_QUINT=1 go test -count=1 -run TestBoundedResponse ./specs`
for seeded Rust simulations and those three observations. To explore all
schedules through five steps with Apalache, run from the repository root

```sh
quint verify --backend=apalache --main=service --invariant=timely --max-steps=5 specs/service.qnt
quint verify --backend=apalache --main=starved --invariant=atMostOnce --max-steps=5 specs/service.qnt
quint verify --backend=apalache --main=starved --invariant=timely --max-steps=5 specs/service.qnt
```

The first two commands should pass. The third should report a violation
after submission and two deferrals. The `starved` module removes the guard
on repeated deferral, so the scheduler can keep ignoring the request
while preserving at-most-once service.
