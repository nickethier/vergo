# A bounded issuer and resource

[issuer.qnt](issuer.qnt) isolates two questions. Can the issuer grant
another epoch before the current one expires? Can a delayed write succeed
after the resource has already accepted a newer token?

One `grant` combines acquisition, issuance and receipt of a fresh token.
Each grant lasts two `tick` actions. During that interval `delay` can
save one write for later and `immediate` can send and process a write in
one step. The `deliver` action consumes the saved write, even after expiry.
The resource checks only the token against its fence. Expiry alone cannot
make it reject a write.

The safety observer tracks the previous grant's deadline and the largest
token ever presented, including rejected writes. It checks both the
decision and the resulting fence. For example, accepting a stale write
while retaining the highest token violates `safe`.

## Reachability at the safety bound

At depth nine, search for both scenarios independently using the same
`init` and `step` as the safety check. The initial state is step zero.

| Observation | First reachable step | Example schedule |
| --- | --- | --- |
| `twoGrants` | 4 | grant, tick, tick, grant |
| `staleRejected` | 7 | grant, delay, tick, tick, grant, immediate, deliver |

The second schedule saves token 1 before the first deadline, accepts token
2 at tick 2 and then rejects token 1. Delivering the saved write before the
immediate one would still allow token 1.

The manifest requires both simulation observations and two independent
Apalache searches through step nine using `bmc_observations`. A successful
safety check alone cannot establish reachability. Each symbolic search
selects the observation by name. The negated predicates `noTwoGrants`
and `noStaleRejection` remain solely for reproducing the
[historical measurements](../../../../research/fenced33c/measure.py).

From the module root, use Quint 0.35 and Java 21.

```sh
vergo verify fenced-issuer
vergo status fenced-issuer
vergo explain fenced-issuer
VERGO_REQUIRE_QUINT=1 go test -count=1 -run '^TestIssuer(Schedules|BMC)$' ./examples/distributed/fenced/abstract
```

`TestIssuerSchedules` uses 1,000 samples, nine transitions and seed 42. It checks the
two observations independently, then requires counterexamples showing a
one-tick-early grant and stale acceptance with an unchanged fence. It
checks the last two ITF states in each counterexample.

`TestIssuerBMC` checks `safe` through step nine. Its extra boundary
controls require no witness for two grants through step three or stale
rejection through step six, then inspect the ITF transitions at steps
four and seven respectively. These smaller searches test the model
and runner separately from the receipt.

## Scope

The [datagram model](../verify/fenced.qnt) splits these actions into
several steps. It also models clients, packet identities, loss, duplication,
partitions, renewal, crash recovery and wall-clock jumps. This smaller
model omits those behaviors and allows one delayed write at a time.
It supplies separate bounded evidence about grant timing and fencing.
No refinement proof connects the two models. The datagram campaign and
[resource restart](../verify/recovery.qnt) check Go against their respective
models.

See [deeper schedules](../../../../docs/history/reports/deeper-schedules.md) for the
same-depth Apalache witness checks and resource measurements.
