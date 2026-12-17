# Distributed Quint helpers

Import just the modules used by your protocol. They define pure transitions
so the importing spec controls action names, nondeterministic choices and
the variables compared with Go. See [the outbox](../examples/distributed/outbox/verify/outbox.qnt)
for an example.

- `network.qnt` models a set of packets. Use a fresh transmission ID for
  every send or duplicate. Keep the logical request ID inside the body.
  Choose the ID from packets whose destination is up and whose link is
  reachable for delivery. Allow drops even while partitioned. Both actions
  remove the chosen packet. Any eligible packet can go first.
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
