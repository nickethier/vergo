# Test a Go service against a Quint model

Use a Quint model to choose inputs and predict the state after each input.
A Go test adapts those inputs to the service. Vergo compares the observed
state at initialization and after every step. It can also check the model
independently, or validate a history produced by the service.

## Try a campaign

From the repository root, use the Go toolchain in `go.mod`, Node with npm,
and a working race detector. Install Java 21 for Apalache and the Lean version
in `lean-toolchain` for the full manifest. Use the same verifier binary for
verification and status.

```sh
npm install -g @informalsystems/quint@0.35.0
go build -o ./vergo ./cmd/vergo
./vergo plan outbox-protocol outbox-conformance
VERGO_REQUIRE_QUINT=1 go test -race -count=1 -v ./examples/distributed/outbox -run '^TestOutboxMBT$'
./vergo verify outbox-kernel outbox-protocol outbox-conformance
./vergo status outbox-conformance --json
```

The static plan reports effective model bounds, selected Go tests and
relationships without running tests. The MBT campaign lives inside Go code.
Call `mbt.Plan(cfg)` there to inspect its effective settings. In this example
the model simulation samples 300 paths up to 28 steps, the bounded check
examines seven steps, and the Go campaign replays one saved trace plus 64
generated traces up to 30 steps each. Those are three different budgets.

Quint downloads the Rust evaluator and Apalache on first use. Set
`VERGO_QUINT_BIN` and `VERGO_JAVA_HOME` to override discovery. Vergo targets
Quint 0.35.x. A missing optional CLI skips generation after checking saved
traces and saved-only gates. A broken explicit override or
`VERGO_REQUIRE_QUINT=1` makes missing Quint an error. Use `-count=1` to
avoid reusing Go test results. Serialize Apalache test packages with
`-p 1` when sharing the default server port.

## Write a first model and adapter

In a module depending on this version of Vergo, create `counter.qnt`
beside the Go test. The model chooses a positive increment once per step.
The observation makes the simulation demonstrate a reachable threshold.

```quint
module counter {
  var n: int
  action init = n' = 0
  action add = {
    nondet amount = 1.to(3).oneOf()
    n' = n + amount
  }
  action step = any { add }
  val safe = n >= 0
  observation reached = n >= 5
}
```

Save the following as `counter_test.go`. Replace the addition with the real
service call when adapting it. Compare a value read independently from the
service. Copying the expected state into the implementation would make the
comparison meaningless.

```go
package counter

import (
    "context"
    "testing"

    "github.com/nickethier/vergo/pkg/mbt"
)

type state struct{ N int }
type driver struct {
    mbt.Dispatcher
    n int
}

func (d *driver) Reset(context.Context) error {
    d.n = 0
    type add struct{ Amount int }
    d.Dispatcher = mbt.Actions(mbt.Bind("add", func(_ context.Context, a add) error {
        d.n += a.Amount
        return nil
    }))
    return nil
}

func (d *driver) Snapshot(context.Context) (state, error) { return state{d.n}, nil }
func (d *driver) Close() error { return nil }

func TestCounter(t *testing.T) {
    mbt.Run(t, mbt.Config[state]{
        Spec: "counter.qnt", Module: "counter", Invariant: "safe",
        Traces: 20, MaxSteps: 8, Seed: "42",
        NewDriver: func() mbt.Driver[state] { return &driver{} },
        Require: map[string]mbt.CoverageGate{
            "adds": mbt.Action("add").AtLeast(10).In(mbt.Generated),
        },
    })
}
```

Use this `vergo.yaml` at the module root. Paths in the manifest are relative
to that root. Paths in a Go test are relative to its package.

```yaml
version: 1
targets:
  - name: counter-model
    engine: quint
    spec: counter.qnt
    module: counter
    invariant: safe
    mode: sim
    observations: [reached]
    samples: 20
    max_steps: 8
    seed: "42"
  - name: counter-go
    engine: go-conformance
    package: .
    tests: [TestCounter]
    implements: [counter-model]
```

Run `vergo plan`, `vergo verify`, then `vergo status`. To check the failure
path, change the handler to `d.n += a.Amount + 1`. Verify again and use the
reported failure file in the commands below. Restore the handler and confirm
that the exact saved execution passes. This negative control catches adapters
that never observe the effect of an input.

## Replay, reduce and keep a regression

`mbt.Run` saves its first failing replay to a private
`.vergo/failures/mbt-*.itf.json` under the module root. Set `SaveFailureDir`
for an exact, unannotated copy in another location. `mbt.Execute` returns a
report and only saves on explicit request, which is useful for mutant tests.
Keep failure files private until you have reviewed them for sensitive data.

```sh
vergo replay -target counter-go .vergo/failures/mbt-EXAMPLE.itf.json
vergo shrink -target counter-go -budget 32 .vergo/failures/mbt-EXAMPLE.itf.json
```

Replace the example filename with the printed path. Add `--json` for scripts.
A reproducible mismatch exits 1 even when a shorter trace was saved. An
incomplete replay exits 2. A passing diagnostic replay exits 0 and leaves
the verification receipts alone. Use `vergo verify` for new evidence.

The selected top-level test must call `mbt.Run` directly. For raw Quint
MBT files, supply `-test` when the manifest lists more than one test.
For example, this command from the Vergo checkout needs no Quint executable.

```sh
./vergo replay -target outbox-conformance -test TestOutboxMBT examples/distributed/outbox/verify/regressions/recovery.itf.json
```

Replay trusts the selected test and uses the expected states in the file.
Automatically annotated files carry the test, spec closure digest, module,
invariant and observed fields. Replay checks that identity. Raw ITF has no such provenance.
Review raw inputs before adding them. Use `RegressionsDir` in the campaign,
copy the repaired case to that directory with an `.itf.json` extension, and
rerun the entire campaign. Keep just one copy of each execution.

Shrinking checks that the mismatch reproduces, removes the unused suffix,
and, with a spec and room to shorten further, searches fresh Quint-generated
histories under a shorter bound. It reruns the selected reduction in a new
bubble. Candidates must match the original failing action, its picks
and every field difference including expected and actual values. This
bounded search need not find a global minimum. Check that it explains the same
underlying bug. A driver error or a coverage failure is not a state mismatch.

A failing **model** check produces a separate `model-*.json` containing
the actual Quint ITF history, bounds, model digest and a rerun command.
Inspect `itf.states` and the final state. Model histories may lack MBT
actions and picks. Do not feed them directly to a Go driver. The standalone
`vergo model` commands use the working directory for failure storage.
For native Go/Lean cases see [native replay](native-conformance.md).

## Design choices and migration

- **Model bounds.** Simulation defaults to 1,000 samples and 20 steps.
  In `mode: bmc`, use either `bmc_max_steps` or `max_steps`. The default
  is five. In `both`, `max_steps` sets the shared bound and
  `bmc_max_steps` overrides it for the solver. Explicit bounds must be
  positive. Use simulation or both for independent observation checks.
- **Campaign sources.** A spec now generates 50 traces by default even
  when regressions are present. The default depth is 25. Set
  `SavedOnly: true` to disable generation explicitly and omit generation
  settings. A directory without a spec is also saved-only. Aliased
  directories and repeated saved executions fail. Execution identity
  includes actions, active picks and model state, ignoring metadata.
- **Coverage.** Use `.AtLeast(n).In(mbt.Generated)` to prevent regressions
  masking generation failures. `Saved` selects both saved directories.
  `Unique` counts distinct executions across all sources. The default
  `All` counts each replay, including repeated generated schedules.
  Thresholds must be positive. `Sequence` allows intervening steps,
  `Consecutive` requires adjacency, and `SamePick("node", "crash", "restart")`
  binds both actions to the same node. Use `Transition` and `Reaches` for
  arbitrary predicates. `mbt.Observation` reads a boolean state variable.
  Quint observation declarations alone are absent from generated ITF.
- **Action inputs.** Each `mbt.Bind` checks all active picks before invoking
  the handler. Use exported struct fields, `quint:"id"` for an explicit name,
  `quint:"ids,set"` for a typed set slice, and `struct{}` for no picks.
  Use `itf.DecodePicks` in existing switch-based drivers. The low-level
  `Driver.Step` and `PickReader` APIs remain available.
- **Snapshots.** Compare every model variable by default. Use `Observe`
  to project away model-only bookkeeping. Test each omission with a
  negative control. Keep the driver fresh for each trace and join workers
  on every exit, including failed steps.
- **Evidence.** `implements` requires a passing generated campaign with
  matching spec path and closure, module and invariant. `uses_kernel`
  checks that the Lean target package is in the ordinary Go dependency
  graph. The adapter and actual kernel invocation remain trusted.
  Existing `links` require current passing results only. List any given
  target in one relationship. Rebuild the verifier and refresh old receipts.
- **Reverse checks.** The artifact method distinguishes exact local
  `linearizability` with observed overlap from `causal_monitor` with a
  participant count. The latter checks one causal order. Review log
  completeness and use order-independent predicates for concurrent events.
  See [trace](../pkg/trace/README.md), [simnet](../pkg/simnet/README.md)
  and the [Quint kit](../specs/README.md).

## Checklist for coding agents

1. Identify an observable effect, name the trusted seams and bound the model.
2. Run `vergo plan --json` and inspect the resolved depth and relationships.
3. Require separate Quint witnesses and Go campaign coverage for every
   important scenario. Include a defect that should fail each layer.
4. Run required-Quint race tests and a saved regression with Quint absent.
5. Use the same binary for `verify` and `status`. Inspect claim tiers,
   method, counts, observation fields and links in JSON. Report the
   checked scope and any remaining assumptions with the result.
