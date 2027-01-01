# Conformance for machine targets
Historical, not current behavior.

Run a bounded sequence of real Go method calls alongside the generated
Lean dispatcher. From the repository root with the pinned Lean toolchain
and a supported Go compiler, run these commands in an isolated job without
secrets. Both drivers execute trusted code.

```sh
go build -o /tmp/vergo ./cmd/vergo
cd testdata/module
/tmp/vergo conform -target events -traces 100 -depth 20 -seed 42 --json
```

This requests 100 independently initialized traces of 20 transitions on
each manifest platform. Depth defaults to 20 and seed defaults to 42.
Both budgets must be positive. Trace mode accepts a machine target in the
auto profile. Use [single-call sampling](../../native-conformance.md) for functions.

## What each step checks

The selected value methods share a local flat record receiver. Each returns
its next state and optionally a boolean. The generated Lean driver calls
`Machine.dispatch`. A temporary Go adapter calls the selected method directly.
Both start from the same generated record. After each comparison, the
coordinator passes each runner its own returned state. Only the action and
its arguments are shared. No later step is sent on that platform after a
disagreement.

For example, one valid history from Remaining = 100 is

| Method | Argument | Next Remaining | Boolean result |
| --- | ---: | ---: | --- |
| Quota.Take | 30 | 70 | true |
| Quota.Take | 80 | 70 | false |
| Quota.Take | 70 | 0 | true |
| Quota.Take | 0 | 0 | true |
| Quota.Reset | | 0 | absent |

A false return counts as a transition. The state appears under
`result[0].Remaining` and the optional boolean under `result[1]`. An absent
boolean occupies no result position. A panic cannot supply a successor.
Package globals persist in the native process. Use deterministic machines
whose state lives in the returned value. Pointer receivers, hidden external
state, arbitrary heaps and concurrent schedules are outside this adapter.

## Generation and hooks

The default generator samples initial record fields and payloads using
boundaries and seeded random values. It also draws arguments from matching
state fields to exercise equality. The dispatcher is total, so every
declared action is enabled by default. Contract preconditions and reachable
initial states are not inferred. Sampling provides evidence over exercised
histories only. The translation and proof fields describe separate receipts.

Internal Go integrations can pass callbacks in `conform.TraceOptions` to
`Machine.Run`. Trace and step indices start at one. Use canonical decimal and
boolean strings in declaration order.

- `Initial` selects a starting record for each trace.
- `Enabled` receives the current record and supplies concrete method and
  argument choices. The seeded generator selects among them. Returning no
  choices before the depth limit makes the run incomplete.
- `Observe` receives a copy of each agreed step for additional checks.

Hook errors and runner errors are incomplete runs. The runner budget is
five minutes per platform. Hooks must return promptly.

## Diagnosing a failure

Exit 0 means every requested step matched. Exit 1 indicates divergence.
Exit 2 indicates an incomplete run and takes precedence across platforms.
The first discrepancy on each platform includes the trace, step, prior
record, method, arguments, both observations and differing field path.

The reported file under `.vergo/conformance/` has kind `machine-trace` and
version 1. It contains the plans, seed, build, contract and model digests,
initial record and every step through the mismatch. Protect these concrete
values as potentially sensitive. See [replay and shrinking](../../native-conformance.md#minimize-a-differential-failure) for reproducing and reducing the saved prefix.

## Check a transition relation with an independent Lean oracle

Pass a trusted Lean file relative to the module root. From `testdata/module`,
run the [quota example](../../../testdata/module/verify/EventsOracle.lean).

```sh
/tmp/vergo conform -target events -traces 100 -depth 20 -seed 42 \
  -oracle verify/EventsOracle.lean --json
```

In this mode each backend must have **at least one legal abstract history**
for the entire observed prefix. A concrete difference increments
`oracle.differing_steps` and can be legal. Omit `-oracle` to require exact
agreement. The oracle runs separately from the generated model. A passing
sample makes no claim that the oracle has a refinement proof.

Define an abstract `TraceState` with structural Boolean equality and two
executable functions.

```lean
traceInitial : List String → List TraceState
traceNext : TraceState → String → List String → List String → List TraceState
```

- `traceInitial` receives the initial record leaves in declaration order
  and returns all compatible abstract states. An empty list rejects the
  initial state at step zero, before either runner receives an action.
- `traceNext` receives one surviving state, the qualified method name,
  the argument leaves and one backend's observation. The observation is
  `["returned", ...]` followed by the new record leaves and the optional
  Boolean, or `["panic"]`. Numbers and booleans use canonical strings.
  A successful Reset emits `["returned", "0"]`, while a rejected Take at
  zero emits `["returned", "0", "false"]`. Include the previous concrete
  record in the abstract state when the relation needs it.

Quota uses a singleton projection to natural numbers. A nondeterministic
machine can instead start with two possible modes. If the first step
commits to one mode, later observations must remain compatible with that
choice. Lean and Go can commit to different modes. The coordinator sends
the same actions to both, threads each returned state independently, and
keeps separate sets of compatible abstract states. State-dependent action
generation uses the model pre-state.

The first empty set stops that platform with exit 1, `oracle_violation`
and `oracle.first_backend` set to `lean`, `go` or `both`. The
`machine-oracle-trace` artifact includes the oracle digest, initial record
and failing prefix. Each step includes the model pre-state in `before`
and the native pre-state in `go_before`. This distinct format is outside
ordinary trace replay.

For each backend, each initialization or transition may produce up to
1,024 candidates in total before deduplication. Exceeding this limit,
hitting the runner timeout, or accepting a panic with no successor state
produces an incomplete run (exit 2). No subset of candidates is silently
substituted.
