# Test a Go service against a Quint model

Use a Quint model to choose inputs and predict the state after each input.
A Go test adapts those inputs to the service. Vergo compares the observed
state at initialization and after every step. It can also check the model
independently, or validate a history produced by the service.

## Start in a fresh module

You need Go 1.26 or newer and nothing else. Install Vergo and Quint.

```sh
go install github.com/nickethier/vergo/cmd/vergo@latest
vergo setup -quint -lean=false -guide=false
```

[`vergo setup -quint`](setup.md#the-quint-install) shows what it downloads and
asks first. It uses a Quint 0.35 that you already have. The `-quint` option is
newer than Vergo v0.2.0. Then create the starter.

```sh
mkdir deadline && cd deadline
go mod init example.org/deadline
vergo init-quint
```

It prints the commands to run next, with the library version that matches your
`vergo` command in place of VERSION. The verification fails on purpose, on the
second busy poll.

```sh
go get github.com/nickethier/vergo@VERSION
go mod tidy
vergo verify
```

If you built Vergo from a checkout, no published library matches it. The
printed command is then `go mod edit -replace`, which links your checkout.

The result shows every step of the run that failed, and what each step changed
in the model. Below them are the two values that differ.

```text
✗ deadline-go: the code and the model disagree
  13 of 20 sequences of steps failed. This is the first:

       start              pending = false, polls = 0
    1  submit()           pending = true
    2  poll(busy: true)   polls = 1
    3  poll(busy: false)  pending = false, polls = 2
    4  submit()           pending = true, polls = 0
    5  poll(busy: true)   polls = 1
    6  poll(busy: true)   pending = false, polls = 2   <-- they differ here

  After step 6:
    pending   model false   code true
```

Follow the generated
[walkthrough](../cmd/vergo/init_quint/README.md#inspect-the-expected-failure)
to replay the failing ITF, fix the Go boundary condition, promote the
case and recheck both targets. The starter counts scheduling steps in polls.
It makes no promise about elapsed time or eventual scheduling.
`init-quint` refuses an existing `vergo.yaml` or `quintstarter/`. It does not
change `go.mod`.

## Connect your own model

Write the model first. Give every step a named action, and add a `val` that
must be true in every state, such as `val safe = balance >= 0`. Then let Vergo
write the Go side. Run this at the module root.

```sh
vergo connect -spec orders/verify/orders.qnt -invariant safe
```

The command reads the model and creates `orders/orders_mbt_test.go`. The file
has a struct with the model's variables, one function for each action with its
inputs already typed, and a test that runs them. It also adds two checks to
`vergo.yaml`. One samples the model by itself and one runs the Go test. Nothing
existing is overwritten.

Fill in each `TODO`:

1. Start your service in `Reset`, in the same state as the model's `init`.
2. Call your code from each action.
3. Read the state back from your code in `Snapshot`. Use `itf.SetOf` where the
   order does not matter.

Then run `vergo verify`. If a run fails, it shows all steps that led there, and
saves them so that you can [replay them](#replay-reduce-and-keep-a-regression).
A run can fail in several ways. The code can end up in another state, return an
error for a step that the model allows, panic, or leave a goroutine running. If
the model breaks its own invariant, Vergo shows those steps instead and does not
test the code.

- The generated test requires every action to run at least once. If one never
  does, raise `MaxSteps` or check the condition that guards it. A test without
  such a requirement still passes, but `vergo verify` lists each action as
  "never tested". Only actions bound with `mbt.Bind` can be listed.
- The generated test sets `Seed`, so every run tries the same sequences. Remove
  it to try new ones each time. A failure still prints and saves its steps.
- The Go check uses the race detector, which needs a C compiler on Linux. Add
  `race: false` to the Go target if your code runs no goroutines.
- For a module with constants, name the instance with `-module`. Your test can
  use short names such as `free` for `pool2::pool::free`, unless two variables
  end in the same name.
- `vergo connect` refuses a model if a step has no action name, or if one
  action name comes with different inputs, because a Go handler could not tell
  those steps apart.

### Requests that your code must refuse

A test tries only the steps that the model allows. Suppose the model reserves
stock on two conditions.

```quint
action reserve(order, n) = all {
  n <= free,
  not(held.keys().contains(order)),
  free' = free - n,
  held' = held.put(order, n),
}
```

No run then reserves too much, or the same order twice. Code that loses stock
in those cases still passes. Give the refusal an action of its own, with the
opposite condition and a state that stays the same. Add it to `step` with the
same `nondet` picks as `reserve`.

```quint
action reserveRefused(order, n) = all {
  or { n > free, held.keys().contains(order) },
  free' = free,
  held' = held,
}
```

Its handler calls the same code, and fails if the code accepts the request.

```go
if d.stock.Reserve(in.Order, in.N) == nil {
	return errors.New("Reserve accepted a request that it should refuse")
}
return nil
```

`vergo connect` names the actions of your model that have a condition.

### What a pass says

A pass is a test result and not a proof. The result says how many sequences
ran, how many were different and how long the longest was. It warns if most of
them were repeats, if the model stopped before `MaxSteps`, or if an action never
ran.

### Code with goroutines and timers

Each generated run happens in a [`testing/synctest`](https://pkg.go.dev/testing/synctest)
bubble. Its clock moves only when every goroutine waits, so a sleep in your
code costs no real time. Vergo also lets all goroutines settle before it calls
`Snapshot`.

For code that talks over a network, give each server a transport that holds
every message until an action delivers or loses it. Then the model decides the
order. The [raft example](../examples/distributed/raft/) does this for an
existing library, without changing it.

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
  separate Apalache bound is five steps.

Inspection works without an existing receipt. It cannot establish that a
gate was reached, a saved case still matches or any evidence is fresh.
Use `vergo regress check` for saved cases and `vergo status` for freshness.

## Read a verification result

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
compiler on Linux. `./vergo setup -quint -guide=false` installs Lean and
Quint. The bounded check also needs Java 21. Simulation does not. Use the same
verifier binary for verification and status.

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
one from `vergo setup -quint`. Set `VERGO_JAVA_HOME` to choose the Java. Quint
downloads Apalache at the first bounded check, and an npm install of Quint also
downloads its evaluator at the first simulation. Vergo targets
Quint 0.35.x. A missing optional CLI skips generation after checking saved
traces and saved-only gates. A broken explicit override or
`VERGO_REQUIRE_QUINT=1` makes missing Quint an error. Use `-count=1` to
avoid reusing Go test results. Serialize Apalache test packages with
`-p 1` when sharing the default server port.

## Write a first model and adapter

This section writes both files by hand to show what each part does. For your
own model, start with [`vergo connect`](#connect-your-own-model).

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

`replay` also shows code that returns an error or panics. `result.status` is
then `driver_error` and not `diverged`, and the exit status is 1 for both.

Read `result.timeline` from top to bottom. It ends at the step that failed. Step
zero represents reset. `call` shows the action with its picks, and `changes` what
it changed in the model. Of more than 100 steps it has the first 20 and the last
80. `result.failure` says what kind of failure it is and which values differ.
The network examples use the integer pick `id` for `deliver`, `drop` and
`duplicate`, shown separately as `packet_id` (a decimal string up to 256
bits). Long actions and picks are abbreviated. Use the ITF for exact data.
In JSON the timeline describes the original input even after shrinking. The text
shows the shorter one.
`result.replay_command` uses the reduced file when available. It is a
POSIX shell command for the module root and is omitted for nonprintable paths.
Treat logs and reports containing picks as sensitive.

The selected top-level test must call `mbt.Run` directly. For raw Quint
MBT files, supply `-test` when the manifest lists more than one test.
For example, this command from the Vergo checkout needs no Quint executable.

```sh
./vergo replay -target outbox-conformance -test TestOutboxMBT examples/distributed/outbox/verify/regressions/recovery.itf.json
```

### Promote a reviewed regression

Review the entire failing execution, including the expected states after the
first mismatch. Confirm that these states are the intended behavior. Repair
the Go service and set `RegressionsDir: "regressions"` in the existing
`mbt.Config`. For the tutorial above, run these commands from the module root.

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

A model edit can invalidate an annotated regression. Preserve the old case
for review and generate a replacement under the new model. Never strip the
annotation to bypass a mismatch. Raw ITF remains usable for historical
replay, with no model identity guarantee. An annotation checks identity
and can detect edits. It cannot prove that the current model admits the
recorded transitions. Keep historical coverage separate from generated
witnesses.

### Shrinking and model counterexamples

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

## Require bounded reachability

A successful safety check can leave an important case unexplored. Require
a separate Apalache search for each named observation at the safety depth.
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
names of local Quint `observation` definitions. Expressions, ordinary
values and handwritten negations cannot substitute for those names.
Each goal inherits the resolved safety depth, including any
`bmc_max_steps` override. The goals may be reached on different paths.

Vergo checks safety first. Then it invokes Quint 0.35 with
`verify --backend=apalache --no-invariant --observation=NAME` separately
for each goal. It validates the selected module, `init`, `step` and
Quint's generated negation against that name. An observation search
cannot discharge the safety check. A missing goal at this bound fails
verification. A timeout or invalid response is inconclusive. Budget one
extra solver invocation per goal within the target timeout.

```sh
vergo plan fenced-issuer
vergo verify fenced-issuer
vergo explain fenced-issuer --json
vergo status fenced-issuer
```

In `result.evidence.report`, compare `simulation.max_steps`,
`bmc.max_steps` and `bmc_observations`. Each reached goal records its
name, backend, search bound, reached step (zero means initial), elapsed
milliseconds, ITF path and byte digest. The report also binds the Quint
version and spec closure. The reached step need not be minimal. See the
[issuer boundary tests](deeper-schedules.md#reproduce-the-evidence) for
separate checks at neighboring depths.

Witnesses can contain integers, Booleans, strings, sequences, finite sets
and nonempty records with simple field names. Vergo parses the declared
types even for empty collections. It checks every state against the same
invocation's Quint trace. Sequence order and repetition matter. Set and
record order are immaterial. Duplicate set members, duplicate fields,
maps, tuples and variants fail validation. Each ITF and IR trace is
limited to 8 MiB, with at most 16 levels of type nesting.

Run `vergo explain fenced-recovery` to compare the initial and final
states of a fresh validated witness. The JSON field
`result.model_witness_diffs` reports the initial value as `Want` and
the final value as `Got`. This read-only comparison omits intermediate
steps and executes no Go campaign. Model witnesses have no Go driver
contract. Keep the private
`.vergo/witness-*.itf.json` files with the receipts. Editing or removing
a referenced file invalidates freshness. Status checks the recorded
bindings and bytes without replaying the solver. The solver, compiler and
local receipt store remain trusted. A pass stays `checked_bounded` and
does not establish liveness or Go implementation correctness.

## Design choices and migration

- **Model bounds.** Simulation defaults to 1,000 samples and 20 steps.
  In `mode: bmc`, use either `bmc_max_steps` or `max_steps`. The default
  is five. In `both`, `max_steps` sets the shared bound and
  `bmc_max_steps` overrides it for the solver. Explicit bounds must be
  positive. Use `observations` for simulation and `bmc_observations` for Apalache.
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

The [experimental TLC runner](../internal/quint/temporal.md) checks one
named temporal property of a finite model. Run these controls in the
Vergo checkout. The second command should exit 1 with a two-state loop.

```sh
vergo temporal -spec internal/quint/testdata/scheduler.qnt -property healthy
vergo temporal -spec internal/quint/testdata/scheduler.qnt -property faulty -step mutant --json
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
