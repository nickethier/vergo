# Conformance for machine targets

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
auto profile. Use [single-call sampling](native-conformance.md) for functions.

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
values as potentially sensitive. See [replay and shrinking](native-conformance.md#minimize-a-differential-failure) for reproducing and reducing the saved prefix.
