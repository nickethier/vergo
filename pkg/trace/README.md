# Check events that you recorded

`trace` checks what a service did against a Quint model, after the fact. Use it
if you cannot choose the order of events, for example with a log from several
servers or with calls from many goroutines.

| You have | Use | It checks |
| --- | --- | --- |
| A list of events for each server, and which message caused which | `Monitor` | That `safe` in the model stays true after every event |
| Calls that overlap, with their results | `Recorder` and `Validate` | That the results fit some order of the calls |

A failure shows the events in order, with the state of the model after each.

```text
the recorded events break the rule of the model

     start        state = 0
  1  a[1] Issue   state = 1
  2  b[1] Redeem  state = 0
  3  b[2] Redeem  state = -1   <-- safe is false here
```

`b[2]` is the second event of server `b`. For calls that fit no order, it shows
the calls, how far the model gets and which call it then refuses. If the model
does not know a recorded event, the message names the event.

## Choose a check

Use `Monitor` for safety checks over events from several processes. Use
`Validate` and a shared `Recorder` when calls have comparable invocation and
return stamps and you need exact linearizability. These APIs can check
different properties of the same service.

## Recording and merging events

Give each node a contiguous sequence beginning at 1. Record a globally
unique transmission ID on both ends of each RPC. A retry with a new send
gets a fresh transmission ID and keeps its logical request ID in the event
payload. Duplicating a packet produces multiple receives for one send.

```go
events := []trace.CausalEvent{
    {Node: "customer", Seq: 1, Receive: "m1", Event: trace.Event{Tag: "Redeem"}},
    {Node: "issuer", Seq: 1, Send: "m1", Event: trace.Event{Tag: "Issue"}},
}
trace.Monitor(t, events, trace.MonitorConfig{Spec: "testdata/credits.qnt"})
```

The [sample monitor](testdata/credits.qnt) sees `Issue` before `Redeem`.
`CausalOrder` sorts by node and local sequence, then uses a FIFO topological
sort with edges for local order and message delivery. It rejects cycles,
sequence gaps, ambiguous sends and receives without sends. Unreceived sends
are allowed. Use a distinct node name for each process incarnation when a
restart resets the sequence counter. In both monitor modes, declare a
recovery dependency if the new process relies on a previous checkpoint.

```go
cfg.Dependencies = []trace.Dependency{{
    Before: trace.EventRef{Node: "issuer-1", Seq: 8}, // durable checkpoint
    After:  trace.EventRef{Node: "issuer-2", Seq: 1}, // recovered state
}}
```

Unknown endpoints and cycles are errors. Each edge excludes schedules.
Declare only observed dependencies. Never infer causality from wall clocks.

## Checking every causal order

For small logs where concurrent ordering matters, use the same monitor
with an explicit budget and the expected terminal sequence of each process.
For example, remove the send and receive identifiers in the credit example.

```go
events := []trace.CausalEvent{
    {Node: "a", Seq: 1, Event: trace.Event{Tag: "Issue"}},
    {Node: "b", Seq: 1, Event: trace.Event{Tag: "Redeem"}},
}
cfg := trace.MonitorConfig{
    Spec: "testdata/credits.qnt",
    Exhaustive: true, MaxOrders: 2,
    FinalSeq: map[string]int{"a": 1, "b": 1},
}
r, err := trace.ExecuteMonitor(t, events, cfg)
if err != nil || r.Status != trace.StatusRefuted {
    t.Fatalf("expected unsafe prefix, got %+v, %v", r, err)
}
```

The single-order check chooses `a` first and passes. Exhaustive checking
also tries `b` first and reports `b[1]` in `r.Witness`. Lowering `MaxOrders`
to one yields `StatusInconclusive`. Restoring an actual message dependency
makes just one order legal and the one-order budget sufficient.

Use `Monitor` or `MonitorFile` for a passing verification gate. These fail
the test on either refutation or inconclusive search. `ExecuteMonitor`
provides a diagnostic result with a nil error for either outcome. Always
inspect its status. Only `StatusPassed` indicates success.

Obtain `FinalSeq` independently of the events being checked, for example
from a test harness that records shutdown acknowledgments. Each declared
process must have at least one event. Missing or unexpected participants
and truncated or extra events fail validation. The declaration is required
for exhaustive mode and optional for the default mode. Supply declarations
and dependencies in the Go test or derive them from the same hashed log
used by `MonitorFile`. Incorrect declarations, uninstrumented dependencies
and incomplete capture before logging remain trusted assumptions.

The number of orders can grow factorially. The checker accepts budgets
from 1 through 4,096 and reports incomplete search when more orders remain,
unless it already found a violation. It caps exhaustive logs at 64 events
and 4,096 additional edges. It evaluates batches of up to 128 orders with
a fresh monitor state per order, at most 1 MiB of event literals and 2 MiB
of generated Quint source per batch. Each batch returns a count of safe
prefixes, including the initial state of each order. On failure this count
locates the first unsafe prefix. No sampled fallback or independence
assumptions are used.

### Measuring the order budget

Use `trace.CountCausalOrders(ctx, events, cfg)` with the same exhaustive
configuration as the monitor to estimate cost before launching Quint.
It checks graph declarations and bounds, ignoring payloads and the spec.
When `Exact` is false, `Orders` is a lower bound of `MaxOrders + 1`.
Handle errors before using the result. Counting provides no safety evidence.
An over-budget run can still find a violation.

For `k` independent chains of length `n`, there are `(k*n)! / (n!)^k`
legal orders. In the paired case both participants must finish each round
before either can advance. Two choices per round give exactly `2^12` orders.

| Graph | Legal orders | Cap | Count result | Count µs | Enumerate µs | Enumeration B/op |
| --- | ---: | ---: | ---: | ---: | ---: | ---: |
| One chain of 64 | 1 | 1 | 1 | 56.6 | 7.46 | 1,560 |
| Two chains of 5 | 252 | 252 | 252 | 15.5 | 34.5 | 13,600 |
| Two chains of 5 | 252 | 251 | ≥252 | 15.3 | 38.1 | 13,600 |
| Three chains of 5 | 756,756 | 4,096 | ≥4,097 | 30.5 | 548 | 19,840 |
| Twelve paired rounds | 4,096 | 4,096 | 4,096 | 27.7 | 667 | 28,160 |
| Twelve paired rounds | 4,096 | 4,095 | ≥4,096 | 28.9 | 625 | 28,160 |

Medians of three runs on a shared Linux amd64 Xeon Platinum 8573C with Go
1.26.12. Counting includes graph construction. Enumeration streams batches
from a prebuilt graph. Both exclude Quint. The [end-to-end measurements](../../research/causal34d/)
include the real monitor, source size, batch counts and process memory.
Run from the module root. The full live benchmark can take several minutes.

```sh
go test ./pkg/trace -run '^TestCausalChains$' -bench '^Benchmark(CausalChains|CountCausalOrders)$' -benchmem -cpu=1 -count=3 -benchtime=200ms
VERGO_REQUIRE_QUINT=1 go test ./pkg/trace -run '^TestCausalChainMonitor$' -count=1 -v
VERGO_REQUIRE_QUINT=1 go test ./pkg/trace -run '^$' -bench '^BenchmarkCausalMonitor$' -benchtime=1x -timeout=90m
```

The monitor test places the only unsafe prefix in the last of 252 orders.
Node `a` issues five credits. Node `b` issues two, then redeems three.
Only running all five `b` events before any `a` event overdraws the balance,
and every final balance is positive. At cap 251 the result must be
inconclusive. At 252 the second batch must refute safety with the exact
prefix `b[1]` through `b[5]`. Changing the last redemption to an issue
yields a pass that exhausts exactly 252 orders.

## Scope of the result

By default the generated Quint check folds one causal order into a deterministic state
machine. It checks `safe` on the initial state and each successive prefix,
freezing at the first violation. The Go merge takes O(n log n) time and O(n)
space. Quint performs at most n updates, with costs dependent on your state
and predicates. The checker materializes the input, including the generated
Quint source, in memory.

Use predicates whose verdict is independent of the order of concurrent
events, such as uniqueness of committed request IDs. A pass covers the
chosen order. For instance, a debit concurrent with an unrelated credit
could go negative under another ordering. Seeing a credit earlier in the
merged stream also cannot establish that it caused the debit. Encode and
check the matching edge explicitly when causality matters.

Use `MonitorFile(t, path, decode, cfg)` for a persisted log. It hashes the
original file bytes before invoking your decoder and emits the digest with
the monitor spec closure. Keep the file inside the module and give its path
relative to the Go test package. Treat the decoder as part of the trusted
adapter. Reject malformed records and preserve exact integer payloads.
`ExecuteMonitor` returns failures for negative controls without emitting a
passing artifact.

## Reading verification evidence

Inspect the artifacts under the Go conformance target in `vergo status --json --full`.
All methods record the resolved Quint module and its source closure digest.
The `method` field identifies what a pass establishes.

| Method | Evidence | Counts |
| --- | --- | --- |
| `linearizability` | An admissible ordering explains every recorded operation. | `ops` counts events, `segments` counts quiescent groups and `max_overlap` is the observed peak number of simultaneous calls. |
| `causal_monitor` | The chosen causal order passes every prefix check. | `ops` counts events and `nodes` counts distinct node identifiers present in the log. |
| `causal_exhaustive` | Every order of the declared graph passes every prefix check. | `orders` is the count checked within `max_orders`, and `exhausted` confirms completion. |

Inspect `vergo verify --json --full` for a refutation. Both causal methods report
the first unsafe prefix in `witness`, in checked order. For example,
`[{"node":"b","seq":1},{"node":"a","seq":1}]` identifies two events to
look up in the original local logs. The final event made the state unsafe.
An unsafe initial state has no event witness and is identified in `error`.
An inconclusive result has no witness either. Check `status` before
interpreting any event list.

Exhaustive artifacts also report `causal_limits`. The event and explicit
dependency caps apply to the log. The byte limits cover rendered event
literals and each generated source file respectively. All batches share
a 600-second Quint timeout, subject to earlier test cancellation.
The configured `max_orders` is separate from these fixed budgets.

`causal_sha256` binds event identities, rendered payloads, message IDs,
declared dependencies, expected participants, terminal sequences and mode
settings for exhaustive checks and single-order checks with declarations.
For persisted logs the separate source digest still covers the raw bytes.

For exact checks, join producers before calling `Validate`. The checker
expects one simulation step per operation and a surviving configuration
after the last segment. A shortened simulation is a validation error.
`Config.MaxOverlap` limits the search. Lower the test's concurrency or
introduce quiescent points if the recorded peak exceeds that budget.

A violation identifies the first failing segment or the unsafe event with
its node and local sequence number. Human-readable segment numbers start
at one. The Go report's `FailingSegment` is a zero-based index.
