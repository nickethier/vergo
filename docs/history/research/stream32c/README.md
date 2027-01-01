# Phase 3.2c stream experiment
Historical, not current behavior.

Can a model step write a frame and leave its delivery to a later step?
With an unbuffered `net.Pipe`, the step needs a separate writer. The
[probes](../../../../research/stream32c/pipe_test.go) exercise three schedules inside `testing/synctest`.

| Schedule | Observed result |
| --- | --- |
| The driver calls Write before it can schedule Read. | Zero bytes transfer. Only the one-second bubble deadline releases the driver. Without it, neither step can progress. |
| One worker writes length-prefixed frames. The driver reads one byte per action. | A partial header leaves the writer blocked. One queued frame fits behind it and a third is refused. Both accepted frames arrive in order without advancing bubble time. |
| The peer closes after the two-byte header and one payload byte. | Write reports three bytes and a closed-pipe error. The worker exits without attempting the queued frame. |

For a future stream driver, model submission, byte delivery and write
completion separately. Expose queue capacity and partial progress. A driver
can wait for quiescence between actions without waiting for a blocked write
to finish. On divergence, close the endpoints and join the worker. A retry
after a short write needs the accepted byte count to avoid repeating a prefix.

This experiment uses a single writer, two accepted frames and native bubble
deadlines. It does not cover racing writers, independent logical timers,
kernel buffers, half-close, TCP retransmission or listener behavior.

Run from this directory. The isolated Go module keeps this research out of
the production test suite.

```sh
go test -race -count=100 -timeout=30s ./...
```

All three probes passed 100 repetitions each on Linux amd64 under Go 1.26.12
and 1.27.5.
