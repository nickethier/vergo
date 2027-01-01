# Native conformance protocol v1

[Design and dependencies](https://github.com/nickethier/vergo/discussions/102)

Resolve a single manifest function in the selected Go build context with
`core.Load`, then pass that root and the same target and platform to
`conform.NewPlan`. The caller owns platform selection. The plan checks
word size and describes the observable boundary. Runners must reject any
ABI they cannot execute faithfully, even when the plan can encode its values.

Positions are zero-based. A method's receiver occupies input[0]. Each flat
record contributes its leaves in declaration order. A value receiver like
Quota.Take returns the updated copy as result[0].Remaining. A writable
receiver instead exposes synthetic state under postState[0]. The two roles
are distinct even when the types match.

See the [equal quota fixture](../internal/conform/testdata/take.json).
Only the case member goes to a runner. Each numeric leaf uses canonical
base-ten text at its declared width. Booleans are the strings true and false.
An error result is the string true when it is non-nil and false when it is nil.
No result occupies zero positions. Observation status uses core.ExecutionStatus
(1 returned, 2 panicked, 3 exhausted, 4 rejected). A missing panic detail
makes no claim about payload equality. Rejection and exhaustion are incomplete.
Infrastructure failures are errors outside the observation protocol.

A replay envelope contains version, plan, evidence and nonempty records.
Build, model and contract identify the inputs to verification. The generator
version and decimal seed record how the cases arose. Reconstruct a trusted
plan before decoding, then compare evidence before execution. A trace extension
will need a distinct schema with an initial state and ordered event selectors.
Independent v1 records never carry state across calls.

## Select a workflow

| Goal | Command in `testdata/module` |
| --- | --- |
| Compare Go and Lean on single calls | `vergo conform -target take` |
| [Check both against an independent specification](#independent-lean-specifications) | `vergo conform -target take -oracle verify/TakeOracle.lean` |
| [Enumerate a bounded domain](#bounded-and-guard-directed-conformance) | `vergo conform -target take -domain verify/TakeDomain.json` |
| [Compare event sequences](#conformance-for-machine-targets) | `vergo conform -target events -traces 100 -depth 20` |

## Compare a manifest target

From the repository root, use the pinned Lean toolchain and a supported Go
toolchain. Run only trusted code in an isolated job without secrets. The
native runner executes package initialization and the Lean driver executes
generated code.

```sh
go build -o /tmp/vergo ./cmd/vergo
cd testdata/module
/tmp/vergo conform -target take -samples 1000 -seed 42 --json
```

The command samples each declared platform separately. With no platform
list, it uses the active Go platform. Each case starts with fresh arguments.
Package globals persist within a batch. Use deterministic functions with
the auto profile and supported scalar or local flat record arguments.
Use [stateful traces](#conformance-for-machine-targets) for machine targets.
Use [explicit heap cases](#compare-pointers-and-slice-windows) for shared record pointers
and slice windows with observable backing identity.
Ambiguous Option adapters and arbitrary heaps are outside single-call
sampling. Fuel-step models get 10,000 visits.

The generator starts with boundary values and then draws pseudorandom
inputs. Counts refer to executions, which may repeat an input. This tests
the translated implementation across the representable input domain.
It does not derive preconditions from a Lean proposition or establish
coverage of the contract. A missing or stale proof does not prevent sampling.
Use `vergo verify take` separately to refresh proof evidence.

| Exit | Meaning |
| --- | --- |
| 0 | Every requested comparison completed and matched. |
| 1 | A completed run found a disagreement. |
| 2 | The run was incomplete, including invalid arguments, errors, rejected inputs or exhausted fuel. |

Incomplete takes precedence across platforms. Check each result's
`mismatched` count even on exit 2. A bare panic match only compares status.
For each affected platform the command saves the first mismatch under
`.vergo/conformance/failure-<digest>.json` and reports its case ID and
observation path. Preserve the named file for diagnosis. It contains concrete
input values, both observations and fingerprints of the build, model and
contract. Treat these files as potentially sensitive.

## Replay saved inputs

Use the failure file printed by `conform`. Paths are relative to the module
root. Replay runs the concrete cases in file order, independently of the
currently installed generator version. It leaves the original file untouched.

```sh
failure=.vergo/conformance/failure-REPLACE_WITH_DIGEST.json
vergo replay "$failure" --json
vergo replay -allow-drift "$failure" --json
```

The first command requires matching Go build, Lean model and contract
fingerprints. Use the second after reviewing a change to one of these
inputs. Both commands require a matching target, platform and field layout
in the current module. Only the trusted manifest supplies executable targets
and platform configuration. Artifact fingerprints are change detectors, not
signatures. Review both the module and the concrete inputs before running.

| Report field | What it compares |
| --- | --- |
| `recorded` | Saved Go against saved Lean |
| `against_saved_lean` | Current Go against saved Lean |
| `against_current_lean` | Current Go against current Lean |
| `reproduced` | Count of cases where both observations repeat exactly |
| `drift` | Which fingerprints changed, when applicable |

The exit code follows the current comparison. A reproduced discrepancy exits
1. A corrected implementation that agrees with today's model exits 0, even
if the old expectation differs. Inspect the historical comparison to decide
whether a behavior change was intended. Incompatible inputs, disallowed
drift and incomplete executions exit 2. The table describes single calls. For a
v1 machine-trace artifact, inspect `trace` for the current step count and
first discrepancy. The `reproduced` count refers to matching saved steps.

## Minimize a differential failure

```sh
vergo replay -shrink -budget 32 "$failure" --json
vergo replay -shrink -admit verify/Admission.lean "$failure" --json
```

Use a single failed call or a machine trace. Shrinking requires matching
fingerprints and cannot be combined with `-allow-drift`. Vergo repeats the
original failure before searching. It tries removing contiguous action
ranges, then simplifies the initial state and scalar arguments. Every
candidate consumes one attempt, including rejected inputs. The default
budget is 32 attempts, plus the initial replay, repeat and final validation.
Each admitted attempt starts both runners afresh. The method, observation
path and pair of outcome classes must still match. The step number may change.

For newly saved single calls, Vergo checks recorded bounds and requires
the matching trusted `-admit` module when an admission digest is present.
Supply the original oracle file for oracle-filtered inputs. Older files
without this metadata can only enforce type checks and an explicitly
supplied predicate. Machine replay uses the manifest's total actions.
Custom external hooks and oracle-specific violation files are outside scope.

The original file is preserved. A stable smaller failure appears under
`shrink.artifact` and still exits 1. No smaller witness means no new file.
An unstable repeat exits 2. The search is deterministic for stable runners
and makes no global minimality claim.

## Export a reviewed counterexample

A mismatch tells you where two implementations disagree. Decide which
behavior the contract requires before you turn either observation into a test.

1. Run `vergo replay -shrink "$failure" --json`. Exit 1 is expected for a
   reproduced discrepancy. Review the inputs, every intermediate state and
   both observations in `result.shrink.artifact`. If no reduction succeeded,
   review the original failure instead. Verify the artifact's SHA-256.
2. Set `reviewed` to that file. Use `-expect lean` to assert the model's
   normal return and receiver state when correcting Go. Use `-expect go`
   to preserve native behavior when correcting the model. Export before
   changing either implementation so the recorded fingerprints still match.
3. Inspect the generated assertions and compare the source and artifact
   digest in the file header with your review. For a Go fix, check that the
   test fails at the intended step, then passes after your change. For a
   model fix, rerun conformance after the correction.

For example, from the quota module root on the recorded platform:

```sh
vergo export -expect lean -out quota_regression_test.go "$reviewed"
go test -count=1 -v -run '^TestVergoRegression_' .
# After the fix, run the same test again and review the staged diff.
git add quota_regression_test.go
git diff --cached -- quota_regression_test.go
```

Export executes trusted Go and Lean code twice in fresh runners. Both runs
must reproduce the same saved differential failure without drift. A single
failed call or a machine prefix is supported. The selected side must return
normally. Oracle violation files can admit multiple legal outcomes and are
rejected. Export checks reproducibility, not global minimality.

Use a new module-relative `_test.go` filename in the target package.
Existing files are never replaced. The test targets the recorded OS and
architecture and uses only Go's standard library. Check that the named test
actually ran on that platform. A trace feeds the returned receiver into the
next method and checks every step. Commit the reviewed test alongside the
fix after checking the concrete values for sensitive data. The artifact,
Lean toolchain and Vergo CLI are unnecessary to run the committed test.

## CI equality challenge

The core job runs [the native gate](../cmd/vergo/native_gate_test.go) on both
supported Go toolchains. To reproduce it on Linux amd64 with the pinned Lean
and either native 386 support or `go_linux_386_exec` on PATH, run

```sh
GITHUB_JOB=core go test -count=1 -v ./cmd/vergo -run '^TestNative(ConformanceGate|GateRejectsMaskedFailures)$'
```

Setting `GITHUB_JOB=core` makes missing Lean fatal even outside Actions.
Use an isolated worker without secrets or persisted checkout credentials.
The test copies the module and builds two CLI binaries. A temporary Go build
overlay changes `>` to `>=` only while rendering the Lean model, including
its quoted interpretation. This simulates a translation error that survives
agreement. The native package and contract stay fixed.

For each of linux/amd64 and linux/386, the baseline must agree on requests
69, 70 and 71 against 70 remaining. Only the middle request may diverge in
the mutant. Go returns (0, true) and Lean returns (70, false). A fresh
mutant process must reproduce the exact saved mismatch with strict replay
on each platform. An incomplete run, a missing runner or a missing artifact
fails the gate. Temporary artifacts are deleted after the test. For real
failures retain the reported `.vergo/conformance/failure-*.json` privately
alongside the source revision and toolchain versions, subject to the input
data's retention policy. Review concrete inputs and observations before
sharing them.

### Timing the gate and larger runs

The verbose test logs CLI builds separately from batch and replay wall
times. One warm-cache Linux amd64 run with Go 1.26.12 and Lean 4.22.0 took
0.38 s and 0.89 s for the two CLI builds, 2.22 s and 2.26 s for both-width
batches, and 1.12 s and 1.27 s for replays. Each invocation includes
adapter compilation and process startup. Timings are diagnostic only.

Keep larger runs outside the gate. With the prebuilt CLI in the fixture
directory as above, estimate marginal throughput by varying batch size.

```sh
for n in 1 10001 1 10001 1 10001; do
  time /tmp/vergo conform -target take -samples "$n" -seed 42
done
```

On the same host, median wall times for linux/amd64 were 1.325 s and
1.666 s. Subtracting the small run's fixed costs gives roughly 29,000
additional comparisons per second including generation and serialization.
This estimate is sensitive to host load and cache state.

## Bounded and guard-directed conformance

Use a small input domain to examine exact boundaries in the [single-call workflow](native-conformance.md).
Run these commands in `testdata/module` with a trusted Vergo binary and an isolated environment. Both the target and optional Lean module execute code.

```sh
vergo conform -target take -domain verify/TakeDomain.json -samples 3
vergo conform -target take -domain verify/TakeDomain.json -samples 64 \
  -admit verify/TakeAdmission.lean --json
```

The [example domain](../testdata/module/verify/TakeDomain.json) contains 64 pairs of integers in [0, 7]. Its declared equality guard prioritizes requests of 4, 3 and 5. The first command visits just those three boundary cases. The second command attempts all 64 pairs and admits the seven positive requests that exactly deplete the available quota. Among those seven, one satisfies the equality guard and none satisfies the implementation's rejection test.

## Domain file

Supply a JSON object with a `bounds` map keyed by every flattened input path. Use canonical decimal strings for inclusive `min` and `max`, or the strings `"false"` and `"true"` for booleans. Bounds must fit the selected target width. File paths are relative to the module root.

An optional `guards` array prioritizes boundaries described by the contract author. Each guard has a `left` input path, an `op` (`==`, `!=`, `<`, `<=`, `>` or `>=`) and a `right` constant string or input path of the same type. Boolean guards support equality and inequality. Guards do not discard inputs.

Vergo also recognizes an unconditional comparison at the root IR entry between input leaves or an input and a constant. It skips branches with prior checks or receiver writes, nested conditions and computed operands. Each recognized guard contributes equality and adjacent candidates within bounds. For two leaves, the generator starts at the lowest overlapping value where possible. Other inputs start at their minima. Remaining combinations follow lexicographic order in plan coordinates, skipping duplicates.

## Interpreting results

- `-samples` limits distinct candidate attempts per platform in this mode. The seed has no effect on enumeration. `domain.size` is the exact Cartesian product before filtering. `domain.truncated` indicates that the limit cut it short. A pass with truncation applies only to attempted and admitted inputs.
- `requested` counts admitted cases that both runners must compare. If admission rejects every candidate, the run is incomplete. Discards appear under `discarded.admission`.
- `domain.subset` compares the admitted set to all representable input combinations. `domain.guards` counts true and false evaluations on admitted cases. These are input predicate counts, separate from execution completion and formal proof coverage.
- The optional [Lean example](../testdata/module/verify/TakeAdmission.lean) defines `admit : List String → Bool` over ordered input leaves and proves that every accepted row decodes to a pair satisfying the restricted precondition. The report records its source digest. The theorem covers this predicate only. Vergo neither infers a sampler from arbitrary Lean propositions nor claims that this predicate captures the full contract.

## Check a bounded domain against a specification

Use the [independent quota specification](native-conformance.md) to check
every admitted pair in the example domain. From `testdata/module`, run

```sh
vergo conform -target take -domain verify/TakeDomain.json -oracle verify/TakeOracle.lean -samples 64 --json
```

The oracle supplies both admission and observation checks. Passing a
second predicate with `-admit` is an error. Guard counts use the admitted
cases. Here all 64 pairs qualify, including requests that exceed the balance.

## Coverage-guided native conformance

Use `-fuzz` to explore one deterministic, single-call target with at least one input. The existing [seeded comparison](native-conformance.md) remains the default. Code under test runs repeatedly, including package initializers. Use an isolated job without secrets.

From the repository root, run the following with a locally built Vergo binary on PATH.

```sh
cd testdata/module
vergo conform -target take -fuzz 30s -samples 500 -seed 42 --json
vergo conform -target take -fuzz 30s -samples 100 \
  -domain verify/TakeDomain.json -admit verify/TakeAdmission.lean
```

## Search and comparison

Vergo builds a package-local test adapter using Go's `-covermode=set` instrumentation. Each admitted candidate runs in a separate process with its own coverage profile. The first input and subsequent inputs that reach previously unseen package blocks become mutation parents. Coverage measures the selected package, including initialization. It supplies a search signal, independent of the proof and the final comparison.

Up to twelve initial attempts use the standard typed generator or the [bounded domain](native-conformance.md) with guard-directed ordering. Subsequent rounds of up to 32 attempts use seeded increments, decrements and bit flips on a parent field, mixed with fresh values. Each mutation wraps within the declared type or narrower explicit bounds. Duplicate rows are skipped. Optional Lean admission applies to both seeds and mutations. An [independent oracle](native-conformance.md) supplies its own admission predicate.

Every completed probe is subsequently checked using ordinary uninstrumented Go and Lean executions, including probes that added no coverage. The first discrepancy produces the usual failure artifact. The coverage corpus is saved separately as a versioned replay artifact containing concrete inputs, both observations, evidence, and any bounds and admission fingerprint. Pass the path from `result[].fuzz.artifact` to `vergo replay` to rerun those cases without instrumentation or generation. Treat these files as sensitive.

## Limits and reporting

- `-samples` caps candidate attempts per platform, including duplicates and filtered inputs. It defaults to 1,000 with a hard maximum of 10,000.
- `-fuzz` sets a positive exploration budget up to five minutes per platform, including admission. The instrumented build has its own five-minute timeout. The ordinary comparison and optional oracle checks run after exploration with their usual limits.
- `fuzz.timed_out` marks an elapsed exploration budget. Pending probes are excluded and counted under `discarded.deadline`. With no completed probes the result is incomplete. Otherwise a pass applies only to completed comparisons.
- `seed_corpus` and `growth` count retained seeds and newly retained mutations. `covered_blocks` counts distinct package blocks. `executions_per_second` includes mutation and admission time but excludes compilation and final comparisons.

The typed mutations are deterministic for a fixed seed, plan and coverage history. Toolchain changes and timing can affect coverage or truncate the sequence. Preserve the concrete corpus for reproducible regression checks.

## Independent Lean specifications

A translation can match native Go exactly and still implement the wrong rule.
Use an executable oracle to check both sets of observations independently.
The oracle is a separate Lean file. It runs in a temporary project without
the implementation or its proof. Run only trusted Lean and Go in isolation.

From the repository root with Vergo installed, try the
[quota reference](../testdata/module/verify/TakeOracle.lean).

```sh
cd testdata/module
vergo conform -target take -oracle verify/TakeOracle.lean -samples 100 -seed 42 --json
```

## Write a reference for a single call

Supply one self-contained module under the target's module root. Define
`admit : List String → Bool` and
`accepts : List String → String → List String → List String → Bool`.
The argument order follows the [wire format](native-conformance.md).

- `admit inputs` selects the test domain before either backend runs. Each
  input is a canonical decimal or boolean string. The receiver comes first.
  Record fields appear in declaration order. For Take the list is
  `[remaining, requested]`. The example parses both numbers as Lean naturals.
  A request exceeding the balance is an admissible call with a false result.
- `accepts inputs status results state` checks one observation. For
  `"returned"`, results contain flattened return values in Go order. State
  contains flattened synthetic receiver updates. Take returns a value copy,
  so `Take(30)` on 100 yields `["70", "true"]` and empty state.
  For `"panic"`, both lists are empty because panic details are unavailable
  in the Lean model. Model rejection or fuel exhaustion makes the check
  incomplete. Those pairs never reach the oracle.

The example computes a deterministic result and compares it with the
projection. For multiple legal outcomes, encode a relation directly. This
example accepts either choice on a function returning a single integer.

```lean
def admit (_ : List String) : Bool := true

def accepts (_ : List String) (status : String)
    (results state : List String) : Bool :=
  status == "returned" && state.isEmpty &&
    (results == ["2"] || results == ["3"])
```

Keep both definitions pure. Admission evaluates a batch of up to ten times
the requested sample count. Only the prefix through the last needed
admission counts toward attempts. An insufficient number of admitted cases
makes the run incomplete.

## Read the report

The platform's `mismatched` count measures exact Go versus Lean differences.
The nested `oracle` report records the source digest, checked count, violations
per backend, cases violating both, and the first violation with input and
both observations. Shared violations contribute to both backend counts.

| Example | Platform status | Oracle status |
| --- | --- | --- |
| Both satisfy the specification and agree | passed | passed |
| Both take an incorrect equality branch and agree | oracle_violation | violated |
| Results differ but the relation allows both | diverged | passed |
| Only one backend violates the relation | diverged | violated |

Either a differential mismatch or a specification violation causes exit 1.
Incomplete runs still take precedence with exit 2. The first oracle violation
is included inline in JSON. The differential replay file only describes an
actual difference between the backends.

The existing proof fields describe the manifest contract. An arbitrary
executable oracle has no audited connection to that contract. Its
`proof_link` is `missing` and `refinement` is `unchecked` even when the contract
has a fresh proof. A passing sample supplies no universal refinement claim.

## Conformance for machine targets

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

## Check a transition relation with an independent Lean oracle

Pass a trusted Lean file relative to the module root. From `testdata/module`,
run the [quota example](../testdata/module/verify/EventsOracle.lean).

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

## Compare pointers and slice windows

Use explicit cases when equal values can hide a difference in sharing. For
example, a function might return the right data from a copy when callers
expect a view into the original slice. Each case builds independent Go
and Lean inputs from the same object table. Only logical IDs cross the
process boundary.

Select a single package function with the auto Lean profile. Save the cases
in a module-relative file and run from the module root. As with other
[native checks](native-conformance.md), run trusted code in an isolated job.

```sh
vergo conform -target update -heap cases.json --json
```

## Pointers

For [Update](../testdata/conformance/m16_memory/probes.go), each object is
a Cell with N and Tag in declaration order. Roots select objects by
one-based index, with zero reserved for nil. Args supplies the trailing
scalar parameters. Use canonical decimal strings or "true" and "false"
for all value leaves.

```json
{
  "version": 1,
  "cases": [
    {"id":"shared", "objects":[["7","9"]], "roots":[1,1], "args":["3"]},
    {"id":"distinct", "objects":[["7","9"],["7","9"]], "roots":[1,2], "args":["3"]},
    {"id":"nil", "objects":[["7","9"]], "roots":[0,1], "args":["3"]}
  ]
}
```

The first call writes through both pointers to the same cell, so both
roots observe N = 11. The second leaves N = 10 and N = 8. Comparing the
return alone would miss a wrong write to the second cell. The artifact
records post-state in root order, with a zero record for each nil root.

## Slice windows

For [Spare](../testdata/conformance/m17_storage/probes.go), the following
case passes a slice with one visible cell and two spare cells.

```json
{
  "version": 1,
  "cases": [{
    "id": "tail",
    "objects": [["4","5","6","7"]],
    "windows": [{"object":1,"offset":1,"length":1,"capacity":3}]
  }]
}
```

The result shares object 1 at absolute offset 2 and exposes 6 and 7.
Specify one window per argument. Reuse an object ID for overlapping or
disjoint views of the same array. A nil window has four zeros. An empty
array referenced by a positive ID produces a non-nil empty slice.

Comparisons include every input backing cell, returned length and capacity,
and all returned cells through capacity. Borrowed inputs are read-only in
the storage model. Writes through aliases of private allocations can be
observed through the returned view. A private result gets the next object
ID with offset zero. Non-nil results with zero capacity use the same
convention because there is no addressable cell to compare.

The optional case field `surplus` specifies how many spare cells Lean
adds on each allocating append. It defaults to zero and accepts 0–64.
Go uses its own allocator. A capacity mismatch can indicate a different
growth policy. Check that assumption before diagnosing a translation error.

## Limits and replay

- Supply 1–256 unique cases with nonempty IDs up to 128 bytes. Each case
  accepts up to 16 roots and 16 reachable objects of up to 64 leaves each.
- Choose either pointers to one local flat record type with scalar arguments
  and results, or borrowed `[]uint64` inputs and one slice result. The
  target must already lower to Vergo's record snapshot or storage model.
  Maps, cycles, nested pointers, methods and generic targets are excluded.
- An invalid graph stops the batch before either runner starts. Panic,
  rejection or runner failure makes the run incomplete. Exit codes are
  0 for agreement, 1 for divergence and 2 for incomplete execution.
- Each completed platform writes a version 1 `heap` artifact, including
  successful runs. Inspect `heap_first` for the first mismatch. Run
  `vergo replay FILE --json` with the reported artifact path. Replay
  requires the original build, contract, model and plan. It reports how
  many records reproduced and compares Go with both saved and current Lean.
  Heap mode does not support shrinking, export or drift overrides.

These cases test the generated implementation on concrete inputs. Use
`vergo verify` separately to check a proof.
