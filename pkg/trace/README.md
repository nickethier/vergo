# Checking distributed event logs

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
are allowed. Check expected participants and log completeness in the test.
A missing suffix, a missing process or an uninstrumented dependency can be
invisible. A new process incarnation that resets its sequence needs a new
node name and an explicit recovery edge if its state depends on prior work.

## Scope of the result

The generated Quint check folds one causal order into a deterministic state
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

Inspect the artifacts under the Go conformance target in `vergo status --json`.
Both methods record the resolved Quint module and its source closure digest.
The `method` field identifies what a pass establishes.

| Method | Evidence | Counts |
| --- | --- | --- |
| `linearizability` | An admissible ordering explains every recorded operation. | `ops` counts events, `segments` counts quiescent groups and `max_overlap` is the observed peak number of simultaneous calls. |
| `causal_monitor` | The chosen causal order passes every prefix check. | `ops` counts events and `nodes` counts distinct node identifiers present in the log. |

For exact checks, join producers before calling `Validate`. The checker
expects one simulation step per operation and a surviving configuration
after the last segment. A shortened simulation is a validation error.
`Config.MaxOverlap` limits the search. Lower the test's concurrency or
introduce quiescent points if the recorded peak exceeds that budget.

A violation identifies the first failing segment or the unsafe event with
its node and local sequence number. Human-readable segment numbers start
at one. The Go report's `FailingSegment` is a zero-based index.
