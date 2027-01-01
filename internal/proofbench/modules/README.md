# Production module replay for L3

This opt-in experiment compares process lifetimes on generated production modules. It never writes receipts. Only run the reviewed [pilot corpus](../README.md) in a trusted checkout. Both Lean source and compiled imports can execute code.

The unmodified production baseline passed all ten expected outcomes in both cache passes with Go 1.26.12, Lean 4.22.0 and Linux amd64. RuleOverflow broke during Go replay, so Lean never received it. The capture pass repeated the same outcomes. A Go test overlay retains temporary projects, including the original failed quick proof before fallback. Capturing adds I/O, so use the unmodified baseline for production timings.

For a controlled comparison, run the same generated sources with the same compiled imports through Lean's frontend. Each invocation reloads its imports. Fresh starts a process for every module. Reuse keeps one process through one rule, including fallback and Audit, then retires it. Both check warning-as-error behavior and the Audit output. These are measurements only. The original production path remains authoritative.

## Results

Milliseconds on a shared host. First is one pipeline per mode. Warm is the median of two subsequent pipelines with the same files and alternating order. The filesystem may already be warm on the first trial. Launch runs through the ready signal. The remaining columns measure request through response. Total excludes teardown, generation, writing oleans, building fallback libraries and the separate final rule inspection. Compare the two modes within this table only.

| Rule | Mode | Pass | Total | Launch | Model | Target | Contract | Failed quick | Proof | Audit |
|---|---|---|---:|---:|---:|---:|---:|---:|---:|---:|
| Inverse | Fresh | First | 14727 | 4148 | 2227 | 1129 | 712 | — | 3025 | 3487 |
| Inverse | Reuse | First | 13303 | 655 | 1782 | 478 | 731 | — | 5667 | 3990 |
| Inverse | Fresh | Warm | 14383 | 4620 | 1949 | 1109 | 692 | — | 3061 | 2953 |
| Inverse | Reuse | Warm | 12917 | 812 | 1880 | 434 | 1534 | — | 4733 | 3524 |
| WithdrawNeverNegative | Fresh | First | 16199 | 3837 | 1253 | 393 | 693 | 5073 | 2366 | 2584 |
| WithdrawNeverNegative | Reuse | First | 13843 | 625 | 907 | 592 | 884 | 5200 | 3272 | 2362 |
| WithdrawNeverNegative | Fresh | Warm | 19868 | 7912 | 1680 | 809 | 751 | 3301 | 3150 | 2264 |
| WithdrawNeverNegative | Reuse | Warm | 15145 | 1555 | 1388 | 485 | 1109 | 4313 | 4117 | 2178 |

Launch savings outweighed higher proof costs in these samples. The production baseline spent 30.4 s building the withdrawal fallback library on its first pass. Process reuse alone does not remove that cost. A preliminary worker exited on a second inverse pipeline. Another received SIGKILL during the withdrawal audit while two other builds ran. The table uses a complete serial rerun. The cause of those exits is unconfirmed. These two rules and short trials cannot establish a general speedup or safe cross-rule reuse.

## Reproduce

Run the [production baseline](../README.md#reproduce) separately. From the repository root, use a new directory and run each command to completion before the next.

```sh
out=$(mktemp -d)
cp -R internal/proofbench/modules "$out/bench"
python3 "$out/bench/capture.py" "$out/projects"
timeout 600 python3 "$out/bench/compare.py" "$out/projects/cold-RuleWithdrawNeverNegative" "$out/projects/cold-RuleInverse" > "$out/results.jsonl"
python3 "$out/bench/summary.py" "$out/results.jsonl"
```
