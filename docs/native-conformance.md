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
Machine targets, ambiguous Option adapters and arbitrary heaps are outside
this command's current scope. Fuel-step models get 10,000 visits.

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
