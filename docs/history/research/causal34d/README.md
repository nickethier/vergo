# End-to-end causal monitor measurements
Historical, not current behavior.

How much of the cost comes from generating orders, and how much work can
we avoid while still checking every prefix? The [Go measurements](../../../../pkg/trace/README.md#measuring-the-order-budget)
put even the 4,096-order traversals below a millisecond on this host.
Running the same shapes through Quint takes seconds to minutes.

## Reproduce

From the repository root, use Go 1.26.12 and Quint 0.35.0 with the Rust
evaluator cached. The Linux sampler requires Python 3.10+ and psutil.

```sh
go test -c -o /tmp/trace.test ./pkg/trace
python3 research/causal34d/measure.py /tmp/trace.test
# For a shorter run, append case names
python3 research/causal34d/measure.py /tmp/trace.test two last early
```

The [benchmark](../../../../pkg/trace/monitor_bench_test.go) checks verdict,
exhaustion, checked orders and exact witness on each iteration. Go timing
covers graph validation, hashing, version lookup, rendering, all Quint
invocations and verdict decoding. It excludes runner resolution, fixture
setup and test cleanup. Go B/op measures cumulative allocations in the
parent. Batch counts and source bytes are reconstructed after timing
using a fixed package-relative import path. Source bytes sum the full
modules sent across batches, including unused schedules in the batch that
refutes. Sampled peak RSS covers the whole run, including setup, this
reconstruction and child processes. Polling every 10 ms may miss peaks,
and shared pages may be counted more than once.

## Results

One iteration per case on a shared Linux amd64 Xeon Platinum 8573C.
These are observations under varying load, including concurrent test
runs. Use the verdicts and counts as regression gates. Timing and RSS
are illustrative.

| Case | Verdict | Orders checked | Batches | Source bytes | Go MiB/op | Monitor s | Tree RSS MiB |
| --- | --- | ---: | ---: | ---: | ---: | ---: | ---: |
| single | passed | 1 | 1 | 1,442 | 0.51 | 1.67 | 133.0 |
| two | passed | 252 | 2 | 6,814 | 0.95 | 3.60 | 135.7 |
| two-short | inconclusive | 251 | 2 | 6,797 | 0.94 | 3.44 | 117.2 |
| last | refuted | 252 | 2 | 6,816 | 0.94 | 4.53 | 119.5 |
| three | inconclusive | 4,096 | 32 | 149,862 | 14.90 | 51.62 | 149.3 |
| paired | passed | 4,096 | 32 | 217,792 | 16.21 | 70.68 | 151.9 |
| paired-short | inconclusive | 4,095 | 32 | 217,747 | 16.20 | 60.26 | 152.0 |
| early | refuted | 1 | 1 | 4,696 | 0.54 | 6.44 | 113.6 |

`single` has 64 sequential events. `two` and `three` have independent
five-event chains. The credit deficit in `last` appears only at the fifth
event of order 252. Every final balance is positive. `two-short` stops one
order before that witness. `early` fails on the first event of the first
three-chain order. `paired` has twelve synchronized rounds with two
possible orders per round. Losing even one order in `paired-short` changes
the claim despite identical batch counts.

## Comparison with the previous checker

For a baseline, use commit `086305d`, copy in `monitor_bench_test.go`,
and widen the private `executeMonitor` and `requireRunner` testing arguments
to `testing.TB`. This runs the same benchmark against the original checker.
In a one-iteration Go benchmark with `-cpu=1`, `three` produced 438,240
source bytes and allocated 68.27 MiB in Go. `paired` produced 587,712 bytes
and allocated 106.00 MiB. The new runs above reduce source by 66% and 63%
respectively, with the same 32 invocations each. Different host loads
and Go CPU settings preclude precise latency comparisons.

A separate comparison ran `two last early` through the sampler with
`GOMAXPROCS=1` for each binary on the same host. Values show baseline → new.

| Case | Go MiB/op | Tree RSS MiB | Monitor s |
| --- | ---: | ---: | ---: |
| two | 3.55 → 0.93 | 182.9 → 124.3 | 6.93 → 6.49 |
| last | 3.55 → 0.94 | 160.2 → 121.4 | 8.16 → 5.84 |
| early | 3.01 → 0.54 | 165.5 → 124.7 | 7.61 → 2.94 |

## Why the search remains complete within its budget

* The optional count memoizes **exact suffix counts** by remaining events.
  Eligibility depends only on predecessors. Prefix safety can depend on
  the entire ordered history, so the monitor never consults this cache.
  A count beyond the cap cannot certify safety or rule out a witness.
* DFS keeps the same canonical order and reuses storage for 128 orders.
  It looks ahead one leaf to distinguish an exhausted graph from a full
  batch with work left. A first-batch violation stops further traversal.
* One arbitrary-precision integer replaces each Quint list of indices.
  Index `i` is in 0 through 63. The first index occupies the low six
  bits. Quint takes the remainder modulo 64 and divides by 64 exactly
  once per event. The known length preserves leading zero digits.
  Every schedule starts from the initial state. The first unsafe prefix
  freezes the fold, so later repairs cannot conceal it.
* Permutation tests cover all forward-edge subsets on four vertices for
  batching and packing, and five for counting. A live 64-event monitor
  checks every position in reverse index order, including the final zero.

The monitor still pays for every batch and every safe prefix. There is
no general reduction in the number of legal orders. When the count exceeds
the budget, consider smaller logs or additional **observed** dependencies.
