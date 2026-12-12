# Vergo

Research prototypes for checking Go implementation properties in Lean. The current end-to-end example is a capacity predicate over three uint64 values.

[Findings and implementation plan](research/findings.md) · [Research design](research/Go-Lean-research-plan.md) · [Integration report](research/results/G/report.md)

## Reproduce the first slice

Use Linux amd64, Go 1.26.12, Lean 4.22.0 with Lake, Python 3.10+ and standard GNU tools. The SSA path fetches pinned Go dependencies. Track A separately uses Lean 4.35.0.

```sh
sh research/preflight.sh
sh research/results/G/ssa.sh
sh research/results/G/replay.sh
```

The first integration command translates public Go SSA into a tiny Lean interpreter input. It checks two equivalent implementations and a counterexample for the wrapping variant. The second command exercises an independent typed-source prototype and change controls. Both trust extraction. Neither verifies a Go executable.

The research snapshots are experiments, with independent contracts and replay instructions in each report. Start with G before running the full set. Keep changes to frozen inputs separate from proof changes.
