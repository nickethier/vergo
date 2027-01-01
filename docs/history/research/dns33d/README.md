# Adopting Vergo with a third-party DNS server
Historical, not current behavior.

Can an existing UDP server run inside a deterministic MBT campaign with
its own codec? [miekg/dns v1.1.74](https://github.com/miekg/dns/tree/v1.1.74)
needed **zero upstream changes**. Its [Server](https://github.com/miekg/dns/blob/v1.1.74/server.go)
accepts a net.PacketConn through ActivateAndServe. The pilot supplies a
simnet socket and uses the upstream ServeMux, handlers, parser and encoder.
A separate Go module pins the dependency and points at the local Vergo
checkout. Run its tests and verification from this directory. Root
`go test ./...` and the root manifest skip the nested module.

## Reproduce

Start at the repository root with Go 1.26+ and Quint 0.35.0 on PATH.
Allow the first run to download dependencies and the Quint Rust backend.

```sh
go build -o ./vergo ./cmd/vergo
cd research/dns33d
go mod download
export VERGO_REQUIRE_QUINT=1
go test -race -count=1 ./...
../../vergo inspect -target dns-go -test TestDNSMBT
../../vergo verify
../../vergo status
../../vergo replay -target dns-go -test TestDNSMBT verify/regressions/reorder.itf.json
go test -race -v -count=100 -run '^TestDNSReplay$' .
```

Once Go dependencies are cached, TestDNSWire and TestDNSReplay also run
offline without Quint. Unset VERGO_REQUIRE_QUINT to allow TestDNSMBT to
skip when the CLI is absent.

## What crosses the seam

The [client](../../../../research/dns33d/wire_test.go) builds two uncompressed A/IN questions with
recursion desired. It independently checks the header, transaction ID,
question and entire packet length against a narrow wire format with golden
vectors. Transaction 1 asks for fail.test. and reaches HandleFailed
(SERVFAIL). Transaction 2 asks for other.test. and hits the default
REFUSED path. Each transmission gets a distinct network ID.

[Quint](../../../../research/dns33d/verify/dns.qnt) schedules up to four outstanding datagrams,
including duplicates. Delivering a request runs the server to quiescence.
The [driver](../../../../research/dns33d/driver_test.go) checks direction and projects every pending
packet, the next network ID and cumulative delivered response counts after
each step. Every duplicate reply counts. The saved 12-step run lets a
newer REFUSED overtake a SERVFAIL, delivers two SERVFAILs and ends with
two requests in flight. Removing the fail.test. registration changes
packet 4 from SERVFAIL to REFUSED at step 4, before the client reads it.

The model requires witnesses for both response codes. The [campaign](../../../../research/dns33d/campaign_test.go)
separately gates generated coverage for both routes in one trace, drops,
duplicates and overtaking. The saved trace must also exhibit overtaking.
The model is simulated (50 samples, 24 steps, seed 42). Go conformance
covers the selected configuration and traces. Neither result establishes
general DNS correctness, concurrent handler interleavings, timeout behavior
or OS socket semantics. UDP required no stream adapter. Durable recovery
has its own [fenced resource example](../../../../examples/distributed/fenced/).

## Adoption measurements

- Physical Go lines including comments and blanks measured with
  `wc -l *_test.go` were 172 for the adapter, 113 for the independent
  client including codec tests and 101 for campaign gates and replay.
- On one Linux race-enabled run, 100/100 clean replays completed 12 steps
  and 100/100 missing-route runs produced the exact step-4 mismatch.
  Median replay durations were 2.46 ms and 1.04 ms respectively. These
  include bubble startup, checking and teardown, exclude ITF loading and
  serve only as local measurements.
- All 200 runs completed teardown. The driver waits for NotifyStartedFunc,
  calls Shutdown and joins the serve loop even on divergence. It checks
  socket retirement and cancellation of the read deadline before closing
  the network and clock. Replay checks that no packets remain. Initialize
  simclock at the bubble's time.Now() because Shutdown interrupts reads
  using an absolute deadline in the past. A clock starting at year one
  would treat that deadline as future work.
