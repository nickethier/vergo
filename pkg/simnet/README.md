# A network that your test controls

`simnet` holds the messages of your code until a test delivers, repeats or loses
them. Nothing leaves the process, and no time passes. The guide
[Test code that sends messages](../../docs/quint-messages.md) uses it in a small
example.

| Your code | Use |
| --- | --- |
| Sends Go values through a function, an interface or a channel | `Router`, which holds messages of any one type |
| Uses a `net.PacketConn`, as UDP does | `Network`, which carries bytes and supports read and write deadlines |
| Uses `net/http`, gRPC or any `net.Conn` | [`Streams`](#connections), which carries connections that can break |
| Saves data that must survive a crash | `Store`, which forgets what was not synced |
| Runs on servers whose clocks differ | `Clock` for a fixed difference, or [simclock](../simclock/) for full control |

The rest of this page has the details.

## Choose where to connect it

Choose the place that matches the service. The [outbox driver](../../examples/distributed/outbox/outbox_mbt_test.go)
injects a typed send function and inbox. Use `Network` when the service
already accepts `net.PacketConn` and the test should exercise its actual
encoder, decoder and deadline handling, as in the [heartbeat driver](../../examples/distributed/probe/probe_mbt_test.go). Either one leaves delivery under
the driver's control. Neither opens sockets or models kernel scheduling.

## Connections

`Streams` stands in for TCP. The code keeps its own `http.Server` and
`http.Client`. Only the listener and the dialer change.

```go
wire := simnet.NewStreams() // inside the synctest bubble
listener, err := wire.Listen("shop")
if err != nil { t.Fatal(err) }
go server.Serve(listener)
client := &http.Client{Transport: &http.Transport{DialContext: wire.Dialer("customer")}}
```

For gRPC, call `wire.Dial(ctx, "customer", address)` in the function for
`grpc.WithContextDialer`. What one side writes stays on its way until the driver
delivers it.

| The driver calls | What the code sees |
| --- | --- |
| `stream.ToServer.Deliver()` | The server can read all that the client wrote so far |
| `stream.ToClient.DeliverBytes(n)` | The client can read the next `n` bytes |
| `stream.Reset()` | Both sides can read what was delivered, and then get `ECONNRESET` |
| `wire.Partition("customer", "shop")` | Nothing arrives and dials wait, so only timeouts notice |
| `listener.Close()` | Later dials fail with `ECONNREFUSED` |

`wire.Stream(1)` is the first connection, and `wire.Streams()` lists all of them.
The [payment example](../../examples/distributed/payment/) runs a client that
tries again after a break or a timeout. The
[gRPC example](../../examples/distributed/grpc/) does the same with gRPC, and says
what is different there.

- A dial succeeds at once if somebody listens. It is not a step of its own.
- A write never blocks, because there is no limit on what is on its way.
- Closing a connection leaves what was written on its way. A request can
  therefore arrive after its client has given up. If bytes arrive at a side that
  has closed, the connection breaks for the other side.
- Timeouts of `net/http` and gRPC follow the time of the bubble. Let it pass
  with `time.Sleep` in the driver. For a protocol of your own that takes its
  time from a [simclock](../simclock/), `wire.UseClock` makes the deadlines of a
  node's connections follow that clock.
- Protocols such as HTTP/2 exchange settings first. If your model has no step for
  that, do it in `Reset`: `for wire.DeliverAll() { synctest.Wait() }`.
- Close the server, the client's idle connections and `wire` in `Close`.
- TLS works on top, but its handshake takes steps too. HTTP/3, and how an
  operating system splits or delays packets, are not covered.

## Typed messages

1. In `Reset`, allocate one `Store` per node and start the services. Give
   each incarnation its own inbox, cancellation path and completion signal.
   A `Router` starts empty with transmission ID 1. Treat packet contents as
   immutable. Copy byte buffers before enqueueing if the sender reuses them.
2. In `Step`, read the action and picks, check decoding errors and route
   the selected packet. `Deliver` consumes the packet and returns it for
   dispatch. Choosing IDs out of order models reordering. `Duplicate` keeps
   the payload and allocates another ID. `Partition` blocks delivery both
   ways, including queued traffic. Drop packets explicitly for permanent loss.
3. Let MBT wait for quiescence before `Snapshot`. Avoid races between
   independent producers for transmission IDs. Serialize their sends or
   compare by stable application IDs if enqueue order is irrelevant. A
   bubble gives deterministic time, but runnable goroutines can interleave.
4. On crash, stop and join the node without a graceful flush. Call
   `Store.Crash` to roll back to the last `Sync`. Recreate all local state
   on restart. Use `NewStore` with a deep copy function for slices, maps or
   pointers. Each sync persists one complete snapshot. Simulate a crash
   between writes by exposing the intermediate step to the driver.
5. In `Close`, cancel outstanding calls, stop timers and join every live
   incarnation. Make shutdown work after partial initialization and a
   mid-trace mismatch. The router owns no goroutines.

## Clock assumptions

Pick an offset in the model's allowed range at startup and inject
`Clock.Now` into each node. An offset bounded by ±d permits pairwise skew
up to 2d. Use `time.NewTimer(clock.Until(localDeadline))` and sample
`clock.Now()` on wakeup. A timer channel carries the shared bubble time.
For example, with +30 ms skew, subtracting the local start from a raw
one-second tick reports 970 ms. All nodes advance at the same rate.
For drift, independent clock jumps and pauses use [simclock](../simclock/).
Its timers only fire when the driver selects them.

## Datagram transport

Create sockets and clocks **inside** the bubble. Inject each socket as a
`net.PacketConn` and use the corresponding clock's `Now` for deadlines.
For example, the following actions schedule an expiry before delivery.

```go
wire := simnet.NewNetwork()
client := simclock.New(time.Now())
server := simclock.New(time.Now())
defer client.Close()
defer server.Close()
defer wire.Close()

a, err := wire.ListenPacket("a", client)
if err != nil { t.Fatal(err) }
b, err := wire.ListenPacket("b", server)
if err != nil { t.Fatal(err) }

if err := b.SetReadDeadline(server.Now().Add(time.Second)); err != nil { t.Fatal(err) }
if _, err := a.WriteTo([]byte("ping"), b.LocalAddr()); err != nil { t.Fatal(err) }
if err := server.Advance(time.Second); err != nil { t.Fatal(err) }
rd, _, err := wire.Deadlines("b")
if err != nil { t.Fatal(err) }
if err := server.Fire(rd); err != nil { t.Fatal(err) }
if err := wire.Deliver(1); err != nil { t.Fatal(err) }

buf := make([]byte, 4)
if _, _, err := b.ReadFrom(buf); !errors.Is(err, os.ErrDeadlineExceeded) { t.Fatal(err) }
if err := b.SetReadDeadline(time.Time{}); err != nil { t.Fatal(err) }
if _, _, err := b.ReadFrom(buf); err != nil { t.Fatal(err) } // receives "ping"
```

### Model boundaries

- Each successful `WriteTo` copies one complete packet into the wire, even
  during a partition or while its destination is down. Use a nonempty
  `simnet.Addr` such as `simnet.Addr("b")`. There is no backpressure,
  MTU, fragmentation, retransmission, TCP stream or OS socket buffer model.
  Bound pending traffic in the spec. `Pending` returns independent copies.
- Choose a transmission ID for `Deliver`, `Drop` or `Duplicate` using the
  same rules as the typed router. Delivering to an unbound name fails
  without removing the packet. `ReadFrom` consumes one delivered datagram
  in FIFO order, discarding any tail that does not fit the buffer.
- `SetDeadline` arms a single shared timer. Replacing just the read or
  write deadline leaves the other direction intact. A zero time clears
  a deadline. A nonzero time at or before local Now expires immediately.
  Future deadlines convert to elapsed delays at registration. Later wall
  adjustments leave these delays unchanged. Advancing the clock only makes
  expiry eligible. Fire the ID returned by `Deadlines` on the socket's clock.
- A delivery commits to the oldest **blocked** reader, or queues the packet
  locally if none is waiting. For a blocked reader, delivering before
  firing wins even if expiry follows immediately. Firing first times out
  every waiting reader. Later reads continue to time out until the deadline
  is cleared or extended, including when data is queued. Writes check expiry
  before enqueueing. Use `synctest.Wait` to establish a blocked read and
  serialize competing service actions when their order matters.
- Closing a socket discards its unread local queue, cancels deadlines and
  unblocks pending reads with `net.ErrClosed`. Closing its clock also
  retires the socket. Idle sockets are detached lazily on subsequent access.
  Close the socket explicitly to release queued data and the listener entry
  promptly. Neither operation retracts packets already sent or
  assigned to readers. Stop and join the old service before binding a new
  socket and clock under the same name. In-flight packets remain deliverable
  to the new listener. Include incarnation IDs in the wire protocol if
  stale packets must be rejected.
- `Network.Close` closes all sockets and discards all remaining transmissions.
  It leaves node clocks to the driver. Clean up on all paths, including
  partial initialization and divergent MBT steps.
