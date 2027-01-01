# How far does the fenced lease check reach?
Historical, not current behavior.

The [datagram model](../../../examples/distributed/fenced/verify/fenced.qnt)
checks the protocol that drives the Go test. Its five-step Apalache check
can cover an acquisition, delivery to the issuer, return of the grant,
a write and delivery to the resource. Even a second grant needs at least
six steps. It requires two requests, two deliveries to the issuer and two
elapsed ticks. A wall-clock jump cannot substitute for either tick.

The [issuer model](../../../examples/distributed/fenced/abstract/) spends the
same two ticks on expiration but collapses the request, grant and reply
into one action. It retains one delayed write. It omits renewal, recovery,
packet identities and network faults. This makes a specific question
tractable within nine steps. Can token 1 succeed after the resource has
accepted token 2?

| Action | Tick | Issued epoch | Held write | Resource fence | Result |
| --- | ---: | ---: | ---: | ---: | --- |
| grant | 0 | 1 | — | 0 | First grant |
| delay | 0 | 1 | 1 | 0 | Writer waits |
| tick | 1 | 1 | 1 | 0 | Lease still active |
| tick | 2 | 1 | 1 | 0 | Lease expires |
| grant | 2 | 2 | 1 | 0 | Second grant |
| immediate | 2 | 2 | 1 | 2 | Resource accepts 2 |
| deliver | 2 | 2 | — | 2 | Resource rejects 1 |

Delivering token 1 just before the immediate write can succeed. The
resource has no way to learn of the new grant until it observes a higher
token. The corresponding [directed datagram control](../../../examples/distributed/fenced/model_test.go)
takes twelve steps and includes a mutant that accepts the stale write while
retaining the higher fence.

## Reproduce the evidence

Run from the repository root with Quint 0.35.0 and Java 21.

```sh
go build -o ./vergo ./cmd/vergo
./vergo verify fenced-protocol fenced-issuer fenced-recovery
./vergo status fenced-protocol fenced-issuer fenced-recovery
VERGO_REQUIRE_QUINT=1 go test -p 1 -race -count=1 -v -run '^(TestIssuerBMC|TestIssuerSchedules|TestRecoveryBMC|TestFencedModel)$' ./examples/distributed/fenced/...
```

- The separate `fenced-issuer` receipt covers `safe` through nine steps.
  Its simulation also requires independent observations of two grants
  and stale rejection within nine steps. With seed 42, 493 of 1,000
  samples reached two grants and 14 reached a stale rejection.
- The receipt also requires two independent [bounded observations](../../quint-reference.md#require-bounded-reachability)
  through step nine. Each search uses the same model, module, initial
  action, transition and safety bound. Inspect the saved ITF paths with
  `vergo explain fenced-issuer`. A missing witness, solver error or timeout
  prevents a passing result.
- [TestIssuerBMC](../../../examples/distributed/fenced/abstract/bounds_test.go)
  separately checks the boundary of each search. Two grants are unreachable
  through step three and reachable at four. A stale rejection is unreachable
  through six and reachable at seven. The test inspects both sides of the
  final ITF transition in each successful witness.
- The control for two grants can omit the delay, reaching the second
  grant at step four. A stale rejection requires the delay and both
  resource decisions. These are different executions.
- The separate [resource test](../../../examples/distributed/fenced/model_test.go)
  checks safety through eight steps, a miss through seven and a hit at
  eight. The final state has fence 2, an empty packet set and decisions
  `[true, true, false]`. In one Linux amd64 run with Quint 0.35.0,
  Apalache 0.62.4 and Java 21, the receipt recorded 14.071 seconds for
  safety and another 14.051 seconds for the observation. These are two
  independent searches within the shared 20-minute target timeout.
  Timings vary with host load.
- The Go campaign implements `fenced-protocol`, `fenced-recovery` and
  the 24-step `fenced-joint` schedule. The datagram model’s 64-step
  simulation, saved executions and five-step symbolic bound are unchanged.
  No proof of refinement transfers the abstract result to datagrams or Go.

## Cost of checking the two models

Historical runs using explicit negations for the two reachability controls
on shared Linux amd64 with four CPUs available, 16 GiB of
memory, Java 21 and Apalache 0.62.4. Each row includes CLI startup,
typechecking and solver startup. Memory is the largest sampled sum of
resident sizes across Vergo and its descendants at 100 ms intervals.
Shared pages can count more than once and brief peaks can be missed.
Treat these numbers as illustrative measurements, with no CI time threshold.

| Model | Predicate | Depth | Result | Wall seconds | Sampled MiB |
| --- | --- | ---: | --- | ---: | ---: |
| Datagram | safe | 5 | checked | 43.67 | 674.8 |
| Datagram | safe | 9 | timed out, inconclusive | 180.09 | 669.8 |
| Issuer | safe | 5 | checked | 17.79 | 445.3 |
| Issuer | safe | 9 | checked | 23.74 | 410.3 |
| Issuer | noTwoGrants | 9 | refuted at 4 | 20.35 | 468.2 |
| Issuer | noStaleRejection | 9 | refuted at 7 | 17.56 | 490.4 |

The nine-step datagram search reached the experiment's 180-second cutoff.
That row establishes neither safety nor a violation at depth nine.
The scheduled datagram check stays at depth five. The two models count
different actions, so comparing these runs cannot establish a speedup
for the same verification problem.

Use the optional [measurement script](../../../research/fenced33c/measure.py)
with Python 3 and psutil. It runs `vergo model verify` in temporary
directories and prints one JSON object per check. It discards diagnostic
files after each run. A timeout yields an incomplete measurement and
a nonzero exit. No timing result confers a verification claim.

```sh
python3 research/fenced33c/measure.py ./vergo --timeout 180
```

## Choosing a causal order budget

For a recorded history, use `trace.CountCausalOrders(ctx, events, cfg)`
with the exhaustive monitor configuration. A successful result gives
either an exact count or a lower bound one above the cap. Run the monitor
separately to check prefix safety. Two independent
chains of five events have 252 orders. Three have 756,756. At the current
cap of 4,096, a clean prefix of the three-chain search is inconclusive.
Conversely, twelve synchronized pairs have exactly 4,096 orders and
can exhaust the frontier at that cap.

The [causal benchmarks](../../../pkg/trace/README.md#measuring-the-order-budget)
separate enumeration cost from Quint execution. A live monitor control
hides the only unsafe prefix in order 252, then restores a positive balance.
Checking only final states or treating the first 251 orders as exhaustive
would miss it.
