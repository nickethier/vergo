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
drift and incomplete executions exit 2. Replay supports v1 single-call
differential records only.
