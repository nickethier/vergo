# Quint testing reference

This page has the details behind [Test a Go service against a Quint
model](quint-testing.md). Start there if you are new to it.

## Inspect a campaign before verification

Use `vergo plan` for a static view. If you trust the checkout, inspect one
top-level test listed in a Go conformance target. For example, run this
from the Vergo checkout.

```sh
vergo inspect -target fenced-conformance -test TestFencedMBT --json
```

**This runs Go code.** Package initialization, setup, deferred calls and
cleanup still run. Select a test that calls `mbt.Run` directly. That call
reports its configuration and skips the rest of the test before creating a
driver, generating traces or reading saved cases. Other entry points such
as `mbt.Execute` can still run a campaign. Missing, skipped, failed and
incompatible tests yield an error. Use a matching Vergo library and CLI.

- `result.campaign` contains the resolved generation limits, observation
  projection, clock isolation (`synctest`), zero-step policy, saved paths
  and each gate's scope and minimum. Paths are module-relative. Empty
  `observe` compares all variables. An empty generation seed requests a
  random seed when the campaign runs. `result.saved_only` means generation
  is disabled.
- `result.models` compares the selected test with each linked Quint plan.
  Check `model_differences` for a different spec, module, invariant or
  saved-only campaign. An `implements` relationship needs a matching
  generated campaign among the target's tests. A plain `links` relationship
  requires fresh evidence without requiring a model match.
- `simulation_differences` compares the campaign's sample budget, steps
  and seed with simulation settings. Different budgets can be intentional.
  For example, fenced MBT requests 100 traces of up to 64 steps. The
  separate bounded check covers five steps.

Inspection works without an existing receipt. It cannot establish that a
gate was reached, a saved case still matches or any evidence is fresh.
Use `vergo regress check` for saved cases and `vergo status` for freshness.

## Read the recorded evidence

- `plan` reads the manifest. Its JSON lists assumptions and marks fields
  supplied at runtime by Go tests. It cannot infer coverage gates from Go code.
- `explain ID --json` for Quint and Go conformance returns `result.plan`,
  `result.evidence` and `result.passed`. Inspection succeeds even when a
  receipt is missing or stale. Use `status` for a CI gate. Only a current,
  completed pass with passing linked targets carries a claim tier.
- For a Quint target, inspect the actual seed, bounds, individual observation
  results and spec closure digest. For Go, inspect
  `result.evidence.report.artifacts`. Each coverage gate names its scope
  (`generated`, `saved`, `unique` or `all`). The `saved_sources` keys match
  `trace_files`. The latter hashes exact bytes. Each source records an
  execution digest and its kind (`raw`, `annotated` or `promoted`). A promoted
  case also records the reviewed source digest. Annotations cannot establish
  reachability in the current model or authenticate the author.
- A causal monitor refutation can include an ordered `witness` of node and
  sequence pairs through the first unsafe prefix. An unsafe initial state
  needs no events. Exhaustive reports include `orders`, `max_orders`,
  `causal_limits` and `exhausted`. Hitting a cap with unexplored orders is
  inconclusive. A canonical monitor checks just one order. Both rely on the
  supplied log and causal dependencies.

### Which test covers each model?

Run `vergo explain fenced-conformance` after verification. Under **Test
evidence**, `TestFencedMBT` matches `fenced-protocol`,
`TestResourceRecoveryMBT` matches `fenced-recovery` and
`TestJointRecoveryMBT` matches `fenced-joint`. Each campaign is
unrelated to the other two models. `TestFencedMonitor` checks causal orders
and supplies no generated campaign. Link freshness is a separate
requirement. Use `result.passed` for the whole target.

In JSON, `result.test_evidence` groups recorded invocations by declared
test. Each row gives the method, status, model relationships and next
command. Model matches apply only to `implements`. Plain `links` and
`uses_kernel` stay at target level. A stale link blocks the target while
other fresh model matches can still be inspected. MBT rows also include
generated and saved counts and individual gate outcomes. Missing or stale evidence leaves the method unknown.
Explaining a target runs no campaign. Only use the suggested inspection
command if you trust the checkout and the test calls `mbt.Run` directly.

### Keep evidence current

Keep local imports inside the Go module. For example, an import of
`wire as w from "../shared/wire"` tracks the bytes of `../shared/wire.qnt`
relative to the importing file and follows its own imports recursively.
A field like `packet.from` is safe to use. Edit a nested dependency and
check that `vergo status` withdraws the claim before you reverify.

Use a matching Vergo library and CLI. Earlier libraries omit per-file
provenance or exhaustive budgets. Upgrade the test dependency and rerun
verification to refresh those receipts.

## Try a campaign

These examples are part of the Vergo repository, so run them from the root of
a checkout. Use the Go toolchain in `go.mod`. The race detector needs a C
compiler on Linux. `./vergo setup -quint -guide=false` installs Lean, Quint
and goint, which runs the bounded check. Use the same verifier binary for
verification and status.

```sh
go build -o ./vergo ./cmd/vergo
./vergo setup -quint -guide=false
./vergo plan outbox-protocol outbox-conformance
VERGO_REQUIRE_QUINT=1 go test -race -count=1 -v ./examples/distributed/outbox -run '^TestOutboxMBT$'
./vergo verify outbox-kernel outbox-protocol outbox-conformance
./vergo explain outbox-conformance
./vergo status outbox-conformance --json --full
```

The static plan reports effective model bounds, selected Go tests and
relationships without running tests. The MBT campaign lives inside Go code.
Call `mbt.Plan(cfg)` there to inspect its effective settings. In this example
the model simulation samples 300 paths up to 28 steps, the bounded check
examines seven steps, and the Go campaign replays one saved trace plus 64
generated traces up to 30 steps each. Those are three different budgets.

Vergo uses `VERGO_QUINT_BIN` if it is set, then a `quint` on `PATH`, then the
one from `vergo setup -quint`. An npm install of Quint downloads its evaluator
at the first simulation. Vergo targets Quint 0.35.x. A missing optional CLI skips generation after checking saved
traces and saved-only gates. A broken explicit override or
`VERGO_REQUIRE_QUINT=1` makes missing Quint an error. Use `-count=1` to
avoid reusing Go test results.

### Choose the engine for the bounded check

Two programs can check every run of a model up to a bound. Both read the same
model and answer the same question.

| `bmc_backend` | How it works | Needs |
| --- | --- | --- |
| `goint` (default) | Visits every state that the model reaches within the bound | goint 0.4.0, from `vergo setup -quint` |
| `apalache` | Turns the model and the bound into a formula for a solver | Java 21, and a download at the first check |

Use Apalache for a model that chooses from a set without an end, such as
`Int.oneOf()`, or from a very large one, such as `0.to(1000000)`. goint refuses
the first and is slow with the second. For most other models goint is much
faster. Set the engine in `vergo.yaml`, or with `-backend apalache` in
`vergo model verify`.

```yaml
  mode: both
  bmc_max_steps: 5
  bmc_backend: apalache
```

Vergo never falls back from one engine to the other. Receipts and reports name
the engine, and a receipt of one does not count for the other.

goint stops at 100 million states or 4 GB of memory. Vergo then reports an error
and no result, because the search has not covered every run within the bound. A
model that never takes a step fails as `vacuous_spec`. Apalache does not notice
such a model.

Vergo looks for goint in `VERGO_GOINT_BIN`, then in its own copy, then on
`PATH`. Set `VERGO_JAVA_HOME` to choose the Java for Apalache. Each Apalache
check starts its own server on a free port, so several can run at the same time.

## Write a first model and adapter

This section writes both files by hand to show what each part does. For your
own model, start with [`vergo connect`](quint-testing.md#connect-your-own-model).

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
vergo shrink -target counter-go .vergo/failures/mbt-EXAMPLE.itf.json
```

Replace the example filename with the printed path. Add `--json` for scripts.
A reproducible mismatch exits 1 even when a shorter trace was saved. An
incomplete replay exits 2. A passing diagnostic replay exits 0 and leaves
the verification receipts alone. Use `vergo verify` for new evidence.

`replay` also shows code that returns an error or panics. `result.status` is
then `driver_error` and not `diverged`, and the exit status is 1 for both.

Read `result.timeline` from top to bottom. It ends at the step that failed. Step
zero represents reset. `call` shows the action with its picks, and `changes` what
it changed in the model. Of more than 100 steps it has the first 20 and the last
80. `result.failure` says what kind of failure it is and which values differ.
The network examples use the integer pick `id` for `deliver`, `drop` and
`duplicate`, shown separately as `packet_id` (a decimal string up to 256
bits). Long actions and picks are abbreviated. Use the ITF for exact data.
In JSON, `failure` and `timeline` describe the original input even after
shrinking. `reduced_failure` and `reduced_timeline` describe the shorter one,
which the text shows.
`result.replay_command` uses the reduced file when available. It is a
POSIX shell command for the module root and is omitted for nonprintable paths.
Treat logs and reports containing picks as sensitive.

The selected top-level test must call `mbt.Run` directly. For raw Quint
MBT files, supply `-test` when the manifest lists more than one test.
For example, this command from the Vergo checkout needs no Quint executable.

```sh
./vergo replay -target outbox-conformance -test TestOutboxMBT examples/distributed/outbox/verify/regressions/recovery.itf.json
```

### Hunt for rare failures

```sh
vergo hunt -target counter-go -test TestCounterMBT -time 30m
```

`vergo hunt` builds the test once, with the race detector unless the target has
`race: false`, and replays new random runs until one fails or `-time` is over
(10 minutes if you leave it out).

- `-steps N` sets the most steps in a run. Without it, runs have up to the
  `MaxSteps` of the test, then twice and four times as many, in turn.
- `-seed N` starts from a given seed. The output names the seed of every hunt,
  and the same seed leads to the same runs in the same order, as long as the
  model, the test's settings and the Quint version stay the same.

A run that takes more than a minute of real time counts as code that hangs. Time
in a run is simulated, so runs normally take milliseconds. For a hang, a data
race, or a panic in a goroutine that ends the process, Vergo looks for the step that does it and
saves the run up to there. `vergo shrink` cannot shorten such a run.

The exit status is 0 if no run failed, 1 if one did, and 2 if the hunt could not
finish, for example because you stopped it with Ctrl-C. Progress goes to standard
error. With `--json`, `status` is `passed`, `diverged`, `driver_error`,
`model_violation`, `crashed`, `race`, `hung` or `stopped`. `hunt` counts the runs, and
`untested` in it lists the actions that no run reached. `artifact` is the file of
the shortest failing run and `original` the one before Vergo shortened it. A hunt
stores no receipts.

### Promote a reviewed regression

Review the entire failing execution, including the expected states after the
first mismatch. Confirm that these states are the intended behavior. Repair
the Go service. `vergo connect` has set `RegressionsDir` in the `mbt.Config`. For
the tutorial above, add `RegressionsDir: "regressions"` and run these commands
from the module root.

```sh
vergo regress add -target counter-go -expect itf .vergo/failures/mbt-EXAMPLE.itf.json
vergo regress list -target counter-go --json
vergo regress check -target counter-go
vergo verify
vergo status
```

Use `-test NAME` if the target lists several tests. All three commands execute
trusted test code to discover the campaign settings. The test must call
`mbt.Run` directly. The explicit `-expect itf` chooses the recorded states
as expectations. Promotion replays the annotated case twice in fresh test
processes. Both must pass. The command creates a new file named by execution
digest in the configured directory. Review the diff, check the reported
source SHA-256, and commit the case with its test. Diagnostic commands issue
no verification receipts. Native Go/Lean cases use [export](native-conformance.md)
to generate standalone Go tests.

List inspects both saved directories, checks metadata and reports each
file's digest and annotation status. Check also replays every saved case
and fails on empty input. Both work without Quint for ordinary MBT drivers.
Keep the exact test name, projection, model module, invariant and spec
closure in sync. Cases promoted by the CLI additionally bind the target,
source digest and execution digest. A plain `go test` has no selected
manifest target, so use `vergo verify` to check that binding. Vergo also
rechecks saved bytes and metadata when it validates a passing receipt.

A model edit invalidates an annotated regression, even an edit to a comment.
`vergo regress update -target ID` replaces every such case in
`RegressionsDir`. It looks for a run of the current model with the same actions
and the same inputs, prefers one with the same initial state, and replays it once.
It writes nothing if one of the cases has no such run or the code fails it, and
`vergo shrink` explains which models it cannot steer. Review the diff, because the
expected states are now those of the current model. Never strip the
annotation to bypass a mismatch. Raw ITF remains usable for historical
replay, with no model identity guarantee. An annotation checks identity
and can detect edits. It cannot prove that the current model admits the
recorded transitions. Keep historical coverage separate from generated
witnesses.

### Shrinking and model counterexamples

Shrinking first checks that the failure reproduces, and removes the steps after
it. Then it looks for a shorter run in two ways. It tries new random runs with
fewer steps. And it leaves steps out of the shortest failing run so far, alone,
in pairs and in longer pieces, until nothing more can go.

Removing a step changes the states after it. Vergo therefore never edits a
trace. It copies the model to a temporary directory, adds conditions that allow
only the wanted actions, and lets Quint compute the run. A pick stays the same
where the model still allows it. Conditions can only remove runs, so every
candidate is a run of your model. If `step` calls `init`, or if the two are in
different modules, Vergo tries only new random runs.

A shorter run counts if it fails after the same action. The same variables must
differ, though their values may be others, because a short run can use the first
order where the long one used the third. If the code returned an error or
panicked, the error must be the same except for numbers. Check that the shorter
run shows the same bug. Vergo repeats it once before it saves it.

`-budget` limits how many candidates run against the code. It is 256 if you do
not set it, and 1024 at most. The search ends after about 45 seconds even if
candidates are left, and says so. Run it again on the new file to go on. It
need not find the shortest run of all.

A failing **model** check produces a separate `model-*.json` containing
the actual Quint ITF history, bounds, model digest and a rerun command.
Inspect `itf.states` and the final state. Model histories may lack MBT
actions and picks. Do not feed them directly to a Go driver. The standalone
`vergo model` commands use the working directory for failure storage.
For native Go/Lean cases see [native replay](native-conformance.md).

## Require bounded reachability

A successful safety check can leave an important case unexplored. Require
a separate search for each named observation at the safety depth.
For example, the root manifest uses this target.

```yaml
- name: fenced-issuer
  engine: quint
  spec: examples/distributed/fenced/abstract/issuer.qnt
  module: issuer
  invariant: safe
  observations: [twoGrants, staleRejected]
  bmc_observations: [twoGrants, staleRejected]
  mode: both
  samples: 1000
  max_steps: 9
  seed: "42"
```

`observations` gates simulation. `bmc_observations` is optional in
`mode: bmc` or `both` and requires an explicit module with local definitions of
`init`, `step` and the safety predicate. Supply distinct
names of local Quint `observation` definitions. Expressions cannot substitute
for those names.
Each goal inherits the resolved safety depth, including any
`bmc_max_steps` override. The goals may be reached on different paths.

Vergo checks safety first. Then it runs `goint verify` with
`--no-invariant --observation=NAME` separately for each goal. The answer has to
name that goal, and the witness has to end at the step that goint reports. With
`bmc_backend: apalache` it runs `quint verify` with the same options, and
validates the selected module, `init`, `step` and Quint's generated negation
against that name. An observation search cannot discharge the safety check. A
missing goal at this bound fails verification. A timeout or invalid response is
inconclusive. Budget one extra search per goal within the target timeout.

```sh
vergo plan fenced-issuer
vergo verify fenced-issuer
vergo explain fenced-issuer --json
vergo status fenced-issuer
```

In `result.evidence.report`, compare `simulation.max_steps`,
`bmc.max_steps` and `bmc_observations`. Each reached goal records its
name, backend, search bound, reached step (zero means initial), elapsed
milliseconds, ITF path and byte digest. The report also binds the Quint and
goint versions and the spec closure. goint finds a shortest run to the goal.
Apalache may find a longer one. See the
[issuer boundary tests](history/reports/deeper-schedules.md#reproduce-the-evidence) for
separate checks at neighboring depths.

A goint witness can contain every value of a model. Vergo checks its header,
the variables of every state and the encoding of the values. Duplicate set
members and duplicate fields fail validation. goint records no types, so there
are none to check.

An Apalache witness can contain integers, Booleans, strings, sequences, finite
sets and nonempty records with simple field names. Maps, tuples and variants
fail validation. Vergo parses the declared types even for empty collections. It
checks every state against the same invocation's Quint trace, with at most 16
levels of type nesting. Sequence order and repetition matter. Set and record
order are immaterial. Each witness and trace is limited to 8 MiB.

Run `vergo explain fenced-recovery` to compare the initial and final
states of a fresh validated witness. The JSON field
`result.model_witness_diffs` reports the initial value as `Want` and
the final value as `Got`. This read-only comparison omits intermediate
steps and executes no Go campaign. Model witnesses have no Go driver
contract. Keep the private
`.vergo/witness-*.itf.json` files with the receipts. Editing or removing
a referenced file invalidates freshness. Status checks the recorded
bindings and bytes without repeating the search. The engine, compiler and
local receipt store remain trusted. A pass stays `checked_bounded` and
does not establish liveness or Go implementation correctness.

## Design choices and migration

- **Model bounds.** Simulation defaults to 1,000 samples and 20 steps.
  In `mode: bmc`, use either `bmc_max_steps` or `max_steps`. The default
  is five. In `both`, `max_steps` sets the shared bound and
  `bmc_max_steps` overrides it for the bounded check. Explicit bounds must be
  positive. Use `observations` for simulation and `bmc_observations`
  for the bounded check.
- **Campaign sources.** A spec now generates 50 traces by default even
  when regressions are present. The default depth is 25. Set
  `SavedOnly: true` to disable generation explicitly and omit generation
  settings. A directory without a spec is also saved-only. Aliased
  directories and repeated saved executions fail. Execution identity
  includes actions, active picks and model state, ignoring metadata.
- **Coverage.** Use `.AtLeast(n).In(mbt.Generated)` to prevent regressions
  masking generation failures. `Saved` selects both saved directories.
  `Unique` counts distinct executions across all sources. Gates now default
  to `Generated` whenever generation is configured and to `All` for saved-only
  campaigns. Use explicit `All` to count each replay, including repeated
  generated schedules. Both `All` and `Unique` can include historical cases.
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
  participant count. The latter checks one causal order. Use
  `causal_exhaustive` to check every legal ordering of a declared graph.
  Supply expected terminal sequences independently of the collected log.
  Exceeding the order budget yields an inconclusive result unless a
  violation was already found.
  See [trace](../pkg/trace/README.md), [simnet](../pkg/simnet/README.md)
  and the [Quint kit](../specs/README.md).

## Driving networked Go services

Use the [heartbeat driver](../examples/distributed/probe/) when adapting
a service that accepts `net.PacketConn`. Create one [simclock](../pkg/simclock/)
per node and pass its `Now` function into the service. Have the model advance
each clock and choose explicitly between eligible timers and pending
datagrams. Use [simnet.Network](../pkg/simnet/) for socket deadlines and
packet delivery. Compare actual wire data, counters and timer deadlines
after quiescence. Close sockets, join workers and retire clocks on every
exit. Native timers still use the shared bubble clock.

The [fenced lease example](../examples/distributed/fenced/) combines
datagrams with atomic storage, an issuer clock that survives process
restarts and a causal monitor for delayed writes. Run
`vergo explain fenced-conformance` after verification to inspect the
coverage gates, saved cases and search budgets.

### Test the invariant itself

A witness shows a scenario happened. It cannot tell you whether the
invariant would catch an incorrect outcome. In the [lease model tests](../examples/distributed/fenced/model_test.go),
a delayed write arrives after the resource has accepted a higher token.
The control must reach a rejection. The mutant accepts the stale write
while preserving the higher token. Checking only the final token would miss
the defect. The opposite error also matters. Rejecting a second write
at the current fence leaves that fence unchanged. Require both decisions
and check the selected packet against the pre-delivery state so a rejected
current token cannot count toward a stale-write gate.

For each control, constrain the schedule using enabled actions, check
the invariant and require the intended observation. Then change the decision
rule, rerun the same schedule and inspect the counterexample at the expected
step. A disabled schedule, timeout or compiler error fails the test.
These directed simulations complement the generated campaign and the
separately bounded model check.

## Check response deadlines and scheduling assumptions

Use the [response helper](../specs/README.md) to count eligible decisions
after a trigger. Require independent witnesses for startup, pending recovery
and completion. A bounded deadline cannot force the scheduler to act.

The experimental `vergo temporal` checks one
named temporal property of a finite model. Run these controls in the
Vergo checkout. The second command should exit 1 with a two-state loop.

```sh
vergo temporal -spec pkg/shared/quint/testdata/scheduler.qnt -property healthy
vergo temporal -spec pkg/shared/quint/testdata/scheduler.qnt -property faulty -step mutant --json
```

Inspect the exact fairness formula and step action together. The scheduler
can keep passing a request between workers while starving it. Assuming the
service itself is fair would exclude that behavior. A diagnostic result
applies only to the specified model and assumptions. It issues no receipt
and establishes no Go liveness guarantee.

## Checklist for coding agents

1. Identify an observable effect, name the trusted seams and bound the model.
2. Run `vergo plan --json` and inspect the resolved depth and relationships.
3. Require separate Quint witnesses and Go campaign coverage for every
   important scenario. Include a defect that should fail each layer.
4. Run required-Quint race tests and a saved regression with Quint absent.
5. Use the same binary for `verify` and `status`. Inspect claim tiers,
   method, counts, observation fields and links in JSON. Report the
   checked scope and any remaining assumptions with the result.

## Experimental temporal diagnostics

Run both scheduler controls from the repository root with Quint 0.35.0 and
goint 0.4.0 available. goint does the check. Quint shows which formula the name
of the property stands for.

```sh
go build -o ./vergo ./cmd/vergo
./vergo temporal -spec pkg/shared/quint/testdata/scheduler.qnt -property healthy
./vergo temporal -spec pkg/shared/quint/testdata/scheduler.qnt -step mutant -property faulty --json
```

The [fixture](../pkg/shared/quint/testdata/scheduler.qnt) has one pending request. Each formula
assumes weak fairness of its own scheduler action on the same state tuple.
While work remains, the scheduler must keep making non-stuttering progress.
In the control, the scheduler can pass the turn once before serving. goint
examines four distinct states and returns `no_violation`. The mutant can
pass forever. Expect `refuted` with a two-state loop back to state 0. Assuming
weak fairness of service itself would rule out that very loop.

Name one property, one initialization action and one step action using simple
identifiers. The defaults are the file stem for the module and `init` and
`step` for the actions. The caller must ensure the selected property has the
intended assumptions for the selected step. Review those assumptions, the
model's finiteness and the reachability of triggers separately. goint warns if
the assumed fairness becomes impossible in some state, and Vergo repeats such a
warning. Deadlock checking is off. A pass covers the finite model under its
assumptions. It supplies no Go liveness guarantee or verification receipt.

## Reading the result

Both text and JSON include the effective selectors, timeout, scope, model
digest and compiled formula when available. For the healthy scheduler, the
formula reads `implies(weakFair(step, Tup(done, turn)), eventually(done))`.
Check that the action in `weakFair` matches the intended fairness policy.
The display uses Quint's prefix notation and keeps references to named
helpers. Inspect their definitions in the model. Complex expressions such
as lambdas fall back to the JSON representation from Quint.

The diagnostic first runs `quint compile --target=json` and checks the
generated initialization, step and single-property wrappers against those
selectors. The selected definition must have the `temporal` qualifier.
The subsequent `goint verify` uses the same selectors, and its answer has to
name the property. goint reads the model with its own parser. This trusts it to
give the formula the same meaning as Quint.

| Exit | JSON `result.status` | Meaning |
| --- | --- | --- |
| 0 | `no_violation` | The search finished without finding a violation. |
| 1 | `refuted` | Read `witness` and `loop_to` to understand the repeating behavior. |
| 2 | `incomplete` | No verdict. Review the error and captured output. Invalid arguments and missing tools can fail before a result exists. |

## Evidence and limits

- The diagnostic records the model closure digest, selectors, tool versions
  and original output. Keep that output private when states or paths contain
  sensitive data. The witness shows what each step changed and which action took
  it. `loop_to` counts the initial state as zero, as the witness does. A behavior
  that stays in a state for ever goes back to that state. These witnesses have
  no Go driver picks.
- A verdict needs a complete search, one answer that names the property, a
  positive state count and a matching exit code. A violation also needs a trace
  with a loop.
- Timeouts, contradictory answers, a search that stops at a limit on states or
  memory, model changes and output above 2 MiB in compilation or 16 MiB in the
  check produce no verdict. Quint 0.35 can truncate
  large JSON output to a pipe even on success. The runner captures compiler
  stdout in a private temporary file, checks the size limit on read and
  removes the file. The limit does not cap temporary disk usage.
  The default timeout is two minutes. goint stops at 4 GB of memory.
