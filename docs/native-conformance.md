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
| [Check both against an independent specification](conformance-specs.md) | `vergo conform -target take -oracle verify/TakeOracle.lean` |
| [Enumerate a bounded domain](conformance-domains.md) | `vergo conform -target take -domain verify/TakeDomain.json` |
| [Compare event sequences](conformance-traces.md) | `vergo conform -target events -traces 100 -depth 20` |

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
Use [stateful traces](conformance-traces.md) for machine targets.
Use [explicit heap cases](conformance-heaps.md) for shared record pointers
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
