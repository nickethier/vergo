# Coverage-guided native conformance
Historical, not current behavior.

Use `-fuzz` to explore one deterministic, single-call target with at least one input. The existing [seeded comparison](../../native-conformance.md) remains the default. Code under test runs repeatedly, including package initializers. Use an isolated job without secrets.

From the repository root, run the following with a locally built Vergo binary on PATH.

```sh
cd testdata/module
vergo conform -target take -fuzz 30s -samples 500 -seed 42 --json
vergo conform -target take -fuzz 30s -samples 100 \
  -domain verify/TakeDomain.json -admit verify/TakeAdmission.lean
```

## Search and comparison

Vergo builds a package-local test adapter using Go's `-covermode=set` instrumentation. Each admitted candidate runs in a separate process with its own coverage profile. The first input and subsequent inputs that reach previously unseen package blocks become mutation parents. Coverage measures the selected package, including initialization. It supplies a search signal, independent of the proof and the final comparison.

Up to twelve initial attempts use the standard typed generator or the [bounded domain](conformance-domains.md) with guard-directed ordering. Subsequent rounds of up to 32 attempts use seeded increments, decrements and bit flips on a parent field, mixed with fresh values. Each mutation wraps within the declared type or narrower explicit bounds. Duplicate rows are skipped. Optional Lean admission applies to both seeds and mutations. An [independent oracle](conformance-specs.md) supplies its own admission predicate.

Every completed probe is subsequently checked using ordinary uninstrumented Go and Lean executions, including probes that added no coverage. The first discrepancy produces the usual failure artifact. The coverage corpus is saved separately as a versioned replay artifact containing concrete inputs, both observations, evidence, and any bounds and admission fingerprint. Pass the path from `result[].fuzz.artifact` to `vergo replay` to rerun those cases without instrumentation or generation. Treat these files as sensitive.

## Limits and reporting

- `-samples` caps candidate attempts per platform, including duplicates and filtered inputs. It defaults to 1,000 with a hard maximum of 10,000.
- `-fuzz` sets a positive exploration budget up to five minutes per platform, including admission. The instrumented build has its own five-minute timeout. The ordinary comparison and optional oracle checks run after exploration with their usual limits.
- `fuzz.timed_out` marks an elapsed exploration budget. Pending probes are excluded and counted under `discarded.deadline`. With no completed probes the result is incomplete. Otherwise a pass applies only to completed comparisons.
- `seed_corpus` and `growth` count retained seeds and newly retained mutations. `covered_blocks` counts distinct package blocks. `executions_per_second` includes mutation and admission time but excludes compilation and final comparisons.

The typed mutations are deterministic for a fixed seed, plan and coverage history. Toolchain changes and timing can affect coverage or truncate the sequence. Preserve the concrete corpus for reproducible regression checks.
