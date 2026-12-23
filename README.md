# ![Vergo — Go beyond tests.](docs/assets/vergo.jpg)

**Vergo checks whether a rule holds for every input covered by a Go function’s contract.** It builds an executable model from your Go code and uses Lean 4 to check a proof against that model. Commit the contract and proof alongside your code, then rerun the check whenever the implementation changes.

[Try it](#try-it) · [Adopt in a Go module](#adopt-in-a-go-module) · [Run in CI](#run-in-ci) · [Examples and CLI reference](docs/examples.md) · [What a pass means](#what-a-pass-means)

## Can this check admit more work than we have capacity for?

```go
func FitsWrap(capacity, used, requested uint64) bool {
    return used+requested <= capacity
}
```

With 90 units in use and a capacity of 100, a request for 10 fits and a request for 11 fails. Both tests pass. Now request the largest possible `uint64`. The sum wraps to **89**, and the check admits the request.

The rule we want is simple. A request should succeed exactly when the **actual total**, before any wraparound, fits. Write that rule once as a [contract](examples/scalars/Fits.json) and use it to check a [different implementation](examples/scalars/scalars.go).

```go
func Fits(capacity, used, requested uint64) bool {
    return used <= capacity && requested <= capacity-used
}
```

The first comparison makes subtraction safe. The second compares the request with the space left. The [proof](examples/scalars/Fits.proof) covers every combination of the three `uint64` inputs, including cases where usage already exceeds capacity.

## Try it

With Go 1.26.12 and Lean 4.22.0 on your `PATH`, run these commands from the Vergo checkout. If you use elan, install the [pinned toolchain](lean-toolchain) with `elan toolchain install leanprover/lean4:v4.22.0`.

```sh
go build -o ./vergo ./cmd/vergo

./vergo witness -pkg ./examples/scalars -func FitsWrap \
  -contract examples/scalars/Fits.json -input 100,90,18446744073709551615

./vergo check -pkg ./examples/scalars -func Fits \
  -contract examples/scalars/Fits.json -proof examples/scalars/Fits.proof
```

- **`model_refuted`** means Lean confirmed that the input you supplied violates the contract. A successful `witness` exits zero.
- **`model_proved`** means Lean checked the proof for the corrected model across the contract’s entire input range.

A failed proof leaves the question open. The code might be wrong, the contract might omit an assumption, or the proof might need work.

## Where Vergo fits

Start with a small decision where a mistake would be expensive and the rule is easy to state independently of the code. Keep tests and fuzzing for callers, integration behavior and cases you haven't thought to specify.

| Engineering question | Example | What the proof covers |
| --- | --- | --- |
| Can a rejected request change quota? | [Quota.Take](testdata/module) | Rejection preserves state. Success deducts exactly the request. |
| Can a sequence of operations lose capacity? | [Reservation state machine](examples/reservation) | Across every finite sequence of reserve, commit, release and cancel, the three buckets still sum to the original capacity. |
| What happens with duplicate keys? | [Binary search](docs/ordered.md) | For sorted `uint64` inputs, search returns the earliest insertion point and reports membership correctly. |
| Can a sort silently drop a duplicate? | [Slice sorting](docs/mutation.md#sorting-replay) | Under the documented size bound, the result is sorted and preserves the count of each value. |
| Can a mixed flag pass as a valid page? | [bbolt page headers](docs/milestones/milestone-7-results.md) | For a stable, non-nil page, the classifier accepts exactly four values. It rejects combinations like `0x03`. |
| Can an increment corrupt another field? | [bbolt header updates](docs/milestones/milestone-8-results.md) | The sequence wraps at 64 bits and the bucket root stays unchanged under exclusive access to a non-nil receiver. |
| Can replacing the root change the freelist decision? | [bbolt metadata](docs/milestones/milestone-9-results.md) | Root replacement preserves the freelist ID. Only the all-ones ID makes the metadata predicate return false. |
| Can the verifier report success on an incomplete run? | [Vergo’s own checks](docs/examples.md#check-vergo-itself) | The acceptance decision requires a positive check count, matching totals and zero failures. The counting logic has separate tests. |

Vergo supports a subset of Go. Value methods, direct helper calls and small records are good starting points. Vergo also supports [read-only pointer methods](docs/modules.md#read-only-pointer-methods) on [nested value records](docs/milestones/milestone-31.md) with a stable, non-nil receiver. Direct scalar helpers can [compose with typed loops, conditional maps and pointer snapshots](docs/milestones/milestone-24.md). [Interface dispatch](docs/milestones/milestone-21.md) is limited to closed sets of supported types. Selected loops and slice algorithms have [specialized profiles](docs/examples.md#choose-a-profile).

## Adopt in a Go module

Install the CLI with `go install github.com/nickethier/vergo/cmd/vergo@latest` and put the Go bin directory on your `PATH`. Your module needs no Vergo dependency. To replay a complete example first, run `(cd testdata/module && vergo verify)` from a Vergo checkout.

### 1. Find a candidate

In your own module, run the following. Replace `.:Quota.Take` with a selector from the scan.

```sh
vergo doctor
vergo scan ./...
vergo explain .:Quota.Take
```

`scan` works without Lean. It lists functions Vergo can model for this build and reports the first blocker for unsupported code. Use `explain` to review how inputs and results are represented before deciding what to prove.

### 2. Agree on the rule

For a module with no manifest yet, initialize it and register the target.

```sh
vergo init
vergo add .:Quota.Take --name take
vergo verify take
```

**Expect the first check to fail.** The scaffold gives you two files to complete. Writing a new proof requires Lean. Running an existing proof only requires the toolchain.

- In `verify/take/Contract.lean`, define the behavior reviewers expect. For example, should a request for exactly the remaining quota succeed? The [example contract](testdata/module/verify/Take.lean) says yes.
- In `verify/take/Proof.lean`, show why the generated model meets that contract. A teammate or coding agent can work on the [proof](testdata/module/verify/TakeProof.lean) while reviewers keep the contract fixed.

To compare the compiled Go method with the generated Lean model on concrete inputs, run `vergo conform -target take`. The [native conformance guide](docs/native-conformance.md) also covers independent specifications, bounded domains, stateful traces, replay and [exporting reviewed failures as Go tests](docs/native-conformance.md#export-a-reviewed-counterexample).

Rerun `vergo verify take`. If it fails, the output shows where the proof stopped and what Lean still needs. Agents can use `vergo verify take --json` for the same facts. A failed proof does not show that the code is wrong. A warning that the rule is always true means the pass says nothing about your code. The [module guide](docs/modules.md) walks through both files. For more complex proofs, [inspect the steps that need justification](docs/obligations.md) alongside their Go source locations.

### 3. Review changes against the same contract

For a refactor, rerun the existing proof first. If the proof depends on the old implementation, update it against the same rule. If the intended behavior changes, review the contract change explicitly.

In the [quota experiment](docs/milestones/milestone-5-results.md), changing `<` to `<=` broke both the method and machine proofs. Reversing the operands and the comparison together preserved both proofs.

## Run in CI

Commit `vergo.yaml`, contracts, proofs and helpers. Ignore `.vergo/`. Pin the toolchains and use a trusted Vergo binary in a clean job. Lean files can execute code, so isolate untrusted contributions from secrets and write credentials.

```sh
set -e
vergo doctor
vergo verify --json --full > vergo-report.json
```

Keep the exit status and archive the report. Check that the expected targets and platforms are present. Removing a target from the manifest can leave the remaining checks green. Locally, `vergo status` reports whether previous results are current. CI should always run a fresh `verify`.

## Quint testing

In a fresh Go module, run [`vergo init-quint`](docs/quint-testing.md#start-in-a-fresh-module)
to reproduce a missed deadline, repair it and save the reviewed execution.
In a trusted checkout, [`vergo inspect -target ID -test NAME`](docs/quint-testing.md#inspect-a-campaign-before-verification)
runs the selected Go test to show MBT settings and linked model differences.
Use `vergo explain ID` to compare a model or test plan with its last run.

[Start with a small Go test](docs/quint-testing.md) to model inputs, bind
typed handlers, require coverage and replay a failing execution. Run
`vergo plan --json` before verification to inspect the model bounds and
the relationships between targets. Use [regress add](docs/quint-testing.md#promote-a-reviewed-regression)
to keep reviewed ITF cases. [Temporal diagnostics](internal/quint/temporal.md)
use TLC to investigate finite models and scheduling assumptions.

## Distributed services

The [durable outbox](examples/distributed/outbox/) runs a coordinator and a
ledger worker in one Go test. The [Quint helpers](specs/) model unreliable
delivery, recovery and fencing. Use [simnet](pkg/simnet/) to schedule the
same faults in Go. For collected logs, [trace.MonitorFile](pkg/trace/monitor.go)
orders events by local sequence and message dependencies and checks a
deterministic Quint monitor at every prefix. [Exhaustive mode](pkg/trace/README.md)
checks all causal orders of a declared log within an explicit budget.

The [heartbeat example](examples/distributed/probe/) runs a binary protocol
over `net.PacketConn`. Its [node clocks](pkg/simclock/) let Quint choose
which happens first when a reply arrives at the exact read deadline.
The [stream experiment](research/stream32c/) covers partial reads and
blocked writers separately.

The [fenced lease](examples/distributed/fenced/) shows when an expired
writer can still act. Follow the lease through issuer recovery, reorder
datagrams and check every causal order of a delayed write. The example
also compares two schedulers under the same fairness assumption.
[Deeper schedules](docs/deeper-schedules.md) shows how a smaller issuer
model reaches stale rejection within nine steps and how to measure the
cost of exhaustive causal ordering. The issuer also requires [bounded
reachability witnesses](docs/quint-testing.md#require-bounded-reachability)
for both grants and stale rejection at its nine-step safety bound.

The [external DNS pilot](research/dns33d/) uses an unchanged Go DNS server
and an independent wire codec. The [TURN pilot](research/turn34c/) races
replies against client deadlines and checks that retries reuse existing
allocations. Each pilot has its own Go module and verification manifest.

The repository's root manifest includes all three distributed examples. Full self-verification
requires Quint 0.35.0 and Java 21 in addition to Go and Lean. Install the CLI
with `npm install -g @informalsystems/quint@0.35.0`. Quint downloads its Rust
evaluator and Apalache on first use. To run just the existing Lean targets,
use `vergo verify evaluator-bool matrix`.

## What a pass means

Vergo reads the selected Go function and its supported dependencies, translates them into a program Lean can run, and checks two things.

1. **Translation agreement.** The generated model agrees with Vergo’s interpreter for the translated program. Where supported, `validate` checks this alone. Even the [loop that skips an addition](docs/examples.md#verify-a-loop) passes this step.
2. **Behavior.** `check` also asks Lean to verify the proof against the selected contract. `verify` runs the configured checks across your module’s target and platform matrix.

The guarantee applies to the model under the contract’s assumptions. You still rely on Vergo’s Go extraction, translation and interpretation of Go behavior. A proof about a reservation method leaves concurrency, persistence, callers and the compiled binary outside its scope.

[Trust boundary](docs/consolidation.md#what-lean-checks) · [CLI examples](docs/examples.md) · [Go language coverage](docs/language-coverage.md) · [Standard library coverage](docs/roadmap.md) · [Research findings](research/findings.md)

The Scholar pays homage to the Go gopher designed by Renée French.
