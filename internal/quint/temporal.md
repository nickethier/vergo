# Experimental temporal diagnostics

Run both scheduler controls from the repository root with Quint 0.35.0 and
Java 21 available. The TLC backend uses the Apalache translator and the TLC
checker shipped in its JAR. Quint may download the JAR on first use. Serialize
the checks with other Apalache jobs sharing the same server port.

```sh
go build -o ./vergo ./cmd/vergo
./vergo temporal -spec internal/quint/testdata/scheduler.qnt -property healthy
./vergo temporal -spec internal/quint/testdata/scheduler.qnt -step mutant -property faulty --json
```

The [fixture](testdata/scheduler.qnt) has one pending request. Each formula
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

## Evidence and limits

- The diagnostic records the model closure digest, selectors, tool banners
  when available and original output. Keep that output private when states
  or paths contain sensitive data. TLC prints state assignments and action
  locations in translated TLA+. The witness records a one-based loop target,
  with stuttering represented as a self-loop on the last concrete state.
  These witnesses have no Go driver picks.
- Quint 0.35 suppresses the detailed TLC transcript with `--out`. The runner
  instead requires a verbose transcript with one temporal search, consistent
  positive state counts, an empty final queue, ordered completion markers and
  a matching process exit and verdict. A violation also needs a recognizable
  state sequence and loop. A changed transcript format may return `incomplete`
  even for a real violation. Check the raw output before adapting the parser.
- Timeouts, unexpected prompts, contradictory verdicts, unrecognized search
  results, model changes and output above 2 MiB per stream produce no verdict.
  The default timeout is two minutes. Unix cancellation targets the process
  group. Other platforms use direct process cancellation. This experimental
  launcher provides no independent JVM memory limit.
