# Driving a cluster inside one synctest bubble

Start with the [outbox driver](../../examples/distributed/outbox/outbox_mbt_test.go).
The transport seam is an injected send function and an inbox. It models
discrete messages. It does not exercise socket behavior, encoding, stream
framing or operating system scheduling.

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
Model drift, independent clock jumps or paused nodes with explicit clock
actions and a separate timer scheduler.
