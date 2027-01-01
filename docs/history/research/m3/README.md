# Milestone 3 · Can guidance reduce proof repair work?
Historical, not current behavior.

**Decision.** Keep raw Lean diagnostics as the default for proof authors. Make the [source-linked inventory](../../../contributor/obligations.md) available on demand. In this pilot, adding the inventory and a catalog of lemma signatures saved two checks on initial proofs and cost three more after equivalent edits. Both treatments reached the same completion rate. The next useful comparison needs harder held-out changes.

## Results

All 24 fresh GPT-6.2 Sol sessions proved the original goal and passed the edited implementation under the same contract. A clean export of the repository regenerated all eight packets and independently replayed the 48 accepted submissions through the Vergo CLI. Median replay time was 1.54 seconds per accepted submission, including extraction and Lean startup.

| Measure | Raw diagnostics | Structured guidance |
|---|---:|---:|
| Original goals solved | 12/12 | 12/12 |
| Edits accepted with unchanged proof | 3/12 | 3/12 |
| Edits solved after repair, among those needing repair | 9/9 | 9/9 |
| Initial checks | 23 | 21 |
| Automatic unchanged checks | 12 | 12 |
| Further repair checks | 11 | 14 |
| Total checks | 46 | 47 |
| Median initial time | 16.55 s | 18.13 s |
| Median edit time including automatic replay | 10.64 s | 12.33 s |
| Median session time | 26.29 s | 32.83 s |

Each row below covers three sessions per arm. Time is elapsed seconds from first display through the edited proof, shown as median and range. Checks include the automatic test of the unchanged proof.

| Task and [edit](../../../../research/fixtures/rewrites.go) | Raw checks | Structured checks | Raw seconds | Structured seconds |
|---|---:|---:|---:|---:|
| K1 Fits, [early rejection](../../../../research/fixtures/cases.go) | 12 | 14 | 21.93 (18.51–22.38) | 20.02 (18.38–33.66) |
| K3 Sum8, reverse operands of addition | 12 | 11 | 26.40 (23.39–32.20) | 30.10 (18.94–30.29) |
| K4 LowerBound, reverse the comparison operands and direction | 12 | 10 | 55.96 (46.69–66.20) | 50.27 (48.00–51.77) |
| K8 Move, express overflow in terms of remaining destination capacity relative to the request | 10 | 12 | 26.19 (25.97–27.90) | 33.06 (32.60–46.35) |

All six unchanged successes were on LowerBound. Lean can reduce the reversed comparison to the same order relation. Every other edit required a revised proof in every session. Even the commuted byte addition broke all six initial proofs. A useful follow-up is to test arithmetic normalization on held-out programs.

The generic [fixed script](../../../../research/m3/replay.py) closed 0/4 original goals. It stalled on a let-bound output for Fits, left induction goals for both loops and failed to close the modular arithmetic for Move. This is a weak engineering baseline chosen during analysis. The [earlier tuned baseline](../results/F/report.md) used handwritten models and different tactics. Neither comparison measures the best available deterministic tactic.

## Method and limits

[Replay pins](../../../../research/m3/replay-pins.json) bind the original freeze by SHA-256 and record four reviewed migrations. Replay checks the pinned hashes before trying any tactics and checks each accepted proof against the current model. The Go fixtures, the Contract, Target and Audit modules that Lean checks, and the trial records are unchanged.
  - The record schema changed the K80 and K81 Move IR digests.
  - Milestone 4 added interpreter operations and refactored agreement certificates in all eight Model modules.
  - [#97](https://github.com/nickethier/vergo/pull/97) shares control-flow joins, so the original Fits model (K10) returns through a helper named `block1`. The accepted proof in t03 used `simp only` with a fixed list of facts and no longer closes. Replay adds `block1` to that list. The other 47 accepted proofs pass as submitted.
  - [#154](https://github.com/nickethier/vergo/pull/154) moved the Sum8 contract from JSON to Lean. The hash of the contract file changed for K30 and K31. The generated Contract module is byte-identical.

- The [freeze](../../../../research/m3/freeze.json) records the target module, model, approved contract, audit, source and IR hashes, Lean version, assignment and lemma signatures. Each task has an original (0) and edited (1) packet on linux/amd64. Go 1.26.12 and Lean 4.22.0 were used. Three assignments per arm per task were shuffled with seed 303. All sessions used the same Sol model and its default reasoning effort.
- Each fresh session received only the two commands below and the common prompt printed by [pilot.py](../../../../research/m3/pilot.py). The display included the executable model, target and proposition. Both arms got Lean output, capped at 3,500 characters per submission. Structured sessions also saw site IDs, hypotheses, goals and fourteen lemma signatures. Both could write auxiliary lemmas. The comparison covers this bundle as a whole.
- Each session had at most 20 submissions and 900 seconds across both stages, starting at first display. A submission includes a fresh Lean project build. Testing the first success unchanged consumed one check. Both original and edited proofs had to pass a downstream audit. [Trial records](../../../../research/m3/trials) preserve submitted declarations, Lean responses, timings and failed attempts, including a rejected placeholder in t08. No trial received a reference proof or a human proof hint. The first two sessions retried the display after a launcher path error before receiving task content. The operator started the t01 timer while confirming the fix.
- Trial authors were instructed to use only the display and submission commands. They shared a host workspace. The Lean subprocess used a private process namespace, read-only source mounts, a cleared environment and disposable build storage. The agent shell restriction was by instruction. This was a cooperative blinded pilot, with no adversarial isolation claim. Do not run unreviewed Lean sources on a trusted host.
- [Raw results](../../../../research/m3/results.csv) include separate check counts, original and edit times, and fresh CLI replay times. The runtime did not expose per-session tokens or billed cost. Those columns are blank. Sessions ran concurrently, so scheduling and machine load affect timing. Three repetitions per cell, familiar algorithms and perfect completion in both arms limit generalization. The pilot tested benign edits. The [defect witnesses](../../../../examples/move/README.md) and [overflow refutation](../../../examples.md#catch-an-overflow) are separate controls, with no defect-discovery credit assigned to trial agents.

## Replay

From a clean checkout with the pinned toolchains and Python 3.10+ on PATH, run

```sh
sh scripts/verify.sh
(cd research/fixtures && go test ./...)
python3 research/m3/replay.py > /tmp/vergo-replay.csv
```

Replay builds a new CLI, verifies the frozen digests and checks each accepted declaration against a freshly generated project. Four expected fixed-script failures print to stderr. A changed freeze or rejected accepted proof exits nonzero. The replay retains observed session durations and measures new replay times.

For new Linux sessions with Bubblewrap installed and a native Lean distribution, build the CLI and select a fresh directory. Keep the checkout, trial logs and reference proofs away from proof authors. Each new session gets its own ID.

```sh
go build -o /tmp/vergo ./cmd/vergo
export VERGO_PILOT="$(mktemp -d)/sessions"
python3 research/m3/pilot.py freeze /tmp/vergo
python3 research/m3/pilot.py t01 show
python3 research/m3/pilot.py t01 check < /path/to/declarations.lean
```

The submitted text consists of Lean declarations including `theorem proved : Contract := by ...`. The harness supplies imports and namespaces. If the automatic edit check fails, run show again before submitting a repair. The original launch prompt used the following pattern with each session ID substituted.

> Blind proof trial t01. Use only exec_command with `python3 /tmp/vtrial.py t01 show` and `python3 /tmp/vtrial.py t01 check <<'EOF'` followed by Lean source and EOF. No other commands, files, tools or outside help. Follow show instructions. Report outcome briefly.
