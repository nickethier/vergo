# Experimental temporal diagnostics
Historical, not current behavior.

Run both scheduler controls from the repository root with Quint 0.35.0 and
Java 21 available. The TLC backend uses the Apalache translator and the TLC
checker shipped in its JAR. Quint may download the JAR on first use. Serialize
the checks with other Apalache jobs sharing the same server port.

```sh
go build -o ./vergo ./cmd/vergo
./vergo temporal -spec pkg/shared/quint/testdata/scheduler.qnt -property healthy
./vergo temporal -spec pkg/shared/quint/testdata/scheduler.qnt -step mutant -property faulty --json
```

The [fixture](../../../pkg/shared/quint/testdata/scheduler.qnt) has one pending request. Each formula
assumes weak fairness of its own scheduler action on the same state tuple.
While work remains, the scheduler must keep making non-stuttering progress.
In the control, the scheduler can pass the turn once before serving. TLC
examines four distinct states and returns `no_violation`. The mutant can
pass forever. Expect `refuted` with a two-state loop back to state 1. Assuming
weak fairness of service itself would rule out that very loop.

Name one property, one initialization action and one step action using simple
identifiers. The defaults are the file stem for the module and `init` and
`step` for the actions. The caller must ensure the selected property has the
intended assumptions for the selected step. Review those assumptions, the
model's finiteness and the reachability of triggers separately. The backend
turns off deadlock checking. A pass covers the translated finite model under
its assumptions. It supplies no Go liveness guarantee or verification receipt.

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
The subsequent `quint verify` uses the same selectors. This trusts Quint
and its translator to check that formula. TLC refers to the combined
property as `q_temporalProps` and cannot independently confirm its source.

| Exit | JSON `result.status` | Meaning |
| --- | --- | --- |
| 0 | `no_violation` | TLC finished the temporal search without finding a violation. |
| 1 | `refuted` | Read `witness` and `loop_to` to understand the repeating behavior. |
| 2 | `incomplete` | No verdict. Review the error and captured output. Invalid arguments and missing tools can fail before a result exists. |

## Evidence and limits

- The diagnostic records the model closure digest, selectors, tool banners
  when available and original output. Keep that output private when states
  or paths contain sensitive data. TLC prints state assignments and action
  locations in translated TLA+. The witness records a one-based loop target,
  with stuttering represented as a self-loop on the last concrete state.
  These witnesses have no Go driver picks.
- Quint 0.35 suppresses the detailed TLC transcript with `--out`. The runner
  instead requires a verbose transcript with one temporal search, positive
  branch and graph depth counts, consistent positive state counts, an empty
  final queue, ordered completion markers and a matching exit and verdict.
  A violation also needs a recognizable
  state sequence and loop. A changed transcript format may return `incomplete`
  even for a real violation. Check the raw output before adapting the parser.
- Timeouts, unexpected prompts, contradictory verdicts, unrecognized search
  results, model changes and output above 2 MiB per stream in either
  compilation or verification produce no verdict. Quint 0.35 can truncate
  large JSON output to a pipe even on success. The runner captures compiler
  stdout in a private temporary file, checks the size limit on read and
  removes the file. The limit does not cap temporary disk usage.
  The default timeout is two minutes. Unix cancellation targets the process
  group. Other platforms use direct process cancellation. This experimental
  launcher provides no independent JVM memory limit.
