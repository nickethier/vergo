# Q-D: Lean + Quint layered verification

## Decision

Keep Lean and Quint results as separate, scoped claims in one packet. Lean proves the extracted pure `Move` model across the full `uint64` input domain. Quint exercises and checks an independently written protocol model, where the important bugs are interleavings and retries, not local arithmetic. Neither establishes Go-ledger conformance or provides an end-to-end proof. Pair this approach with trace validation or MBT before claiming a verified Go concurrent shell.

## Reproduce

From `research/quint/tracks/qd-lean-quint-layer/` with the research Quint installation available:

```sh
export PATH="/usr/local/go/bin:$HOME/.elan/bin:$PWD/../../node_modules/.bin:$PATH"
export JAVA_HOME=/usr/lib/jvm/zulu-21-amd64
export PATH="$JAVA_HOME/bin:$PATH"
go test -v -count=1 ./...
```

Go 1.27.0, Lean 4.22.0, Quint 0.35.0 (Rust evaluator 0.8.0), Apalache 0.62.4, Java 21.0.10. The test emits one `EVIDENCE ` line containing JSON; strip that prefix to save the packet. Both the Vergo binary and the Apalache working directory live in `t.TempDir()`. The Go fixture is imported via the local module replacement for deterministic native checks and read directly by Vergo for extraction.

## Results against the research rubric

All rows used **zero edits to the SUT**. Harness size: 127 Quint lines, 360 Go runner lines + 66 Go integration-test lines, and an 11-line Lean refutation. Costs are run wall times, including process startup but excluding the one-time Vergo build from per-engine times. The full verbose test run passed in 27.825 s. There is no generic Go replay driver; the native test directly calls the original fixtures for M2 and M3.

| Fixture / control | Outcome and scope | Wall time | Diagnostic / Go reproducer |
|---|---|---:|---|
| C1 clean | `passed_clean`: Lean `model_proved`; Rust simulation plus reachability gate; Apalache bounded safety | Lean 2.252 s; Rust 1.034 s; Apalache 13.602 s | No counterexample. |
| C1-M1 `LockGapTOCTOU` | `mutant_caught` in Quint capacity check; outside Lean `Move` scope | Rust 0.658 s | Two successful checks race before publication. Counterexample ends with `held=4 > A=3`, though `A+B` still equals the initial total. ITF gives the schedule at model level; no deterministic native goroutine reproducer without a scheduling seam. |
| C1-M2 `DoubleCommit` | `mutant_caught` in Quint at the second debit; outside Lean `Move` scope | Rust 0.625 s; native <0.01 s | Native deterministic reproducer: `NewVariant(2,0,MutantDoubleCommit)`, `Reserve("0",1)`, `Commit("0")` twice; both commits return true and the final pool is `(0,2)`. |
| C1-M3 `OverflowKernel` | `mutant_caught` by Lean refutation; `mutant_missed` by bounded Quint equality check | Lean 2.523 s; Apalache 5.523 s; native <0.01 s | Native deterministic reproducer: `NewVariant(1,MaxUint64,MutantOverflowKernel)`, reserve and commit 1; final pool `(0,0)`. Clean `Move` rejects and keeps `(1,MaxUint64)`. |
| Stutter-only spec (gate control) | `mutant_caught` as `vacuous_spec`; no sampled safety violation | Rust 1.006 s | Every reachability count is zero despite simulator success; no Go counterpart. |

The same `Move` theorem still succeeds for M1 and M2: both ledger branches use the unchanged `Move` kernel. `MoveWrap` fails the original Lean proof (`unknown`), which alone would not establish a defect. The harness then checks an axiom-free Lean theorem against the emitted `MoveWrap` model: IR/model agreement, the exact result `(0,0,true)` at `(A=1,B=2^64−1,n=1)`, and negation of the contract.

### Bounded domains and gate

- The ledger model has two request IDs, initial `A ∈ 1..5`, `B ∈ 0..5`, `A+B ≤ 5`, and request amounts `1..5`. Reserve, commit, abort and retry compete at action boundaries. `safe` checks conservation, nonnegative balances, reservation capacity and accounting, and per-ID commit-once behavior. Apalache checks through depth 4; Rust runs 2,000 traces with `--max-steps=12 --seed=19`.
- `--witnesses` counts traces observing Reserve, Commit, Abort, a successful idempotent Reserve retry, full source utilization, and two pending IDs. Clean counts in that order: 1,860 / 1,184 / 971 / 202 / 1,187 / 311. The stutter-only mutant hits none. Missing or malformed counters are tool errors; a valid zero count blocks the clean Apalache claim and is labeled `vacuous_spec` at this budget, not a proof of unreachability. Quint 0.35.0 deprecates this CLI flag and does not expose its counts in `--out` JSON, so the prototype parses its text and fails closed.
- The separate kernel check compares the entire `Move` and `MoveWrap` result tuple for all 216 inputs `(A,B,n) ∈ (0..5)^3`, initialized exhaustively with one stutter transition. It uses explicit modulo `2^64` for `MoveWrap`, but this domain cannot reach a wrap; bounded success is expected and does not say the mutant is correct.

## Evidence envelope and trust boundary

Schema excerpt (digest values omitted):

```json
{
  "version": 1,
  "input_sha256": {"transfer.go": "…"},
  "spec_sha256": {"ledger.qnt": "…"},
  "toolchain_sha256": {"quint": "…", "apalache_jar": "…"},
  "trust_boundary": ["The Go/Quint refinement is hand-reviewed, not proved."],
  "results": [{
    "id": "clean_bmc", "tier": "checked_bounded", "status": "no_violation",
    "engine": "apalache 0.62.4",
    "domain": {"initial_a": [1,5], "initial_b": [0,5], "total_at_most": 5,
               "amount": [1,5], "request_ids": [0,1], "max_steps": 4}
  }]
}
```

Each result also carries its claim and wall time; sampled reachability carries counts and seed, refutations carry input/output or a trimmed ITF state sequence, and Lean results carry Vergo build-input/IR fingerprints. The packet never upgrades `simulated` or `checked_bounded` to `proved_unbounded`. `refuted` means the claim is false in the identified engine/model, not necessarily that the Go shell was replayed.

The arithmetic bridge is a review obligation: map `uint64` to nonnegative Quint integers, rewrite `n > MAX−B` to `B+n ≥ 2^64`, and match both balances and the flag, including unchanged rejection and nonwrapping success. The shell bridge is separate: map mutex critical sections to atomic actions, model the intentional lock gap as two actions, abstract rejected calls as stutter, and allow only one in-flight eligibility check per ID. `retry` changes only the observation flag. No fairness, scheduler, implementation linearizability, large-ID behavior or Go/Quint refinement was proved. Tool digests identify selected artifacts, not a hermetic toolchain or running-server attestation; trust the Vergo frontend/Lean kernel and the Quint/Rust/Apalache/Z3 toolchains within their respective claims.

Before building a framework, standardize claim-scoped evidence, machine-readable reachability results, and a reusable ITF counterexample envelope. Require explicit conformance evidence before connecting the two proof layers automatically.
