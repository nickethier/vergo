# A clock that your test controls

A `simclock.Clock` is the clock of one server. Its time moves only when the test
says so, and a timer that is due fires only when the test picks it. A test can
then try what happens if a reply comes just before a timeout, or just after it.
You need it only for that. Vergo's tests already run in a
[`synctest`](https://pkg.go.dev/testing/synctest) bubble, where ordinary sleeps
and timers cost no real time.

## Give the clock to your code

| Your code calls | Pass it |
| --- | --- |
| `time.Now` | `clock.Now` |
| `time.Sleep`, `time.After` | `clock.Sleep`, `clock.After` |
| `time.NewTimer`, `time.AfterFunc` | `clock.NewTimer`, `clock.AfterFunc` |
| `time.NewTicker` | `clock.NewTicker` |
| `context.WithTimeout`, `context.WithDeadline` | `clock.WithTimeout`, `clock.WithDeadline` |
| `SetReadDeadline` on a `net.PacketConn` | the clock, in [`simnet.Network.ListenPacket`](../simnet/) |

Functions with the same signature, such as `Now`, `Sleep` and `WithTimeout`, fit
a field like `WithTimeout func(context.Context, time.Duration) (context.Context, context.CancelFunc)`.
`NewTimer` and `NewTicker` return types of this package, so take a small function
there instead.

```go
type Worker struct {
	Tick func(time.Duration) (ticks <-chan time.Time, stop func())
}

// In the program, and in the test:
real := func(d time.Duration) (<-chan time.Time, func()) { t := time.NewTicker(d); return t.C, t.Stop }
fake := func(d time.Duration) (<-chan time.Time, func()) { t := clock.NewTicker(d); return t.C, t.Stop }
```

`clock.Waiting()` lists what waits, with its kind and its deadline, the earliest
first. That is how a test finds the timers that your code creates itself.

```go
next := clock.Waiting()[0] // for example a context that expires in 5 seconds
if err := clock.Advance(next.Deadline - clock.Elapsed()); err != nil { t.Fatal(err) }
// The timeout is due now. Deliver a reply here to let the reply win.
if err := clock.Fire(next.ID); err != nil { t.Fatal(err) }
```

## Drive a clock

Allocate one `simclock.New(start)` per running node inside the test bubble.
Pass it to the node and its [datagram endpoint](../simnet/README.md). Use a
fixed start instant from the model. A clock owns no goroutines and advances
only when the driver takes a step.

```go
a := simclock.New(time.Unix(100, 0))
defer a.Close()
short := a.NewTimer(2 * time.Second)
long := a.NewTimer(3 * time.Second)
if err := a.Advance(3 * time.Second); err != nil {
    t.Fatal(err)
}
// Both are eligible. The model chooses to fire the later deadline first.
if err := a.Fire(long.ID()); err != nil {
    t.Fatal(err)
}
tick := <-long.C
if !tick.Equal(a.Now()) || !short.Stop() {
    t.Fatal("unexpected timer state")
}
```

## Mapping model choices to Go

| Operation | Effect |
| --- | --- |
| `Advance(d)` | Add a nonnegative duration to wall and elapsed time. To model drift, choose different increments per node. Enforce rate and skew bounds in the model. |
| `Adjust(delta)` | Move only wall time, including backwards. `Now()` strips process-local monotonic readings. Measure intervals with `Elapsed()`. |
| `Pause()`, `Resume()` | Ignore advances while paused. Already due timers stay eligible. To suspend the node entirely, also withhold its fire and delivery actions. |
| `Eligible()` | List every due handle in registration order. `Deadline(id)` gives a pending timer's absolute elapsed deadline. |
| `Fire(id)` | Commit one eligible timer. A channel receives the current local wall time. A callback runs synchronously outside the clock lock. |
| `Stop()`, `Reset(d)` | Revoke the old handle and discard any unread tick. Reset uses a new generation. Both return whether the previous handle was awaiting Fire. |

Choose the fire order explicitly, including ties with packet delivery,
cancellation and close. In a synctest driver, wait for handlers to finish
or reach quiescence between choices. `synctest.Wait` does not advance these
clocks. Standard `time.Sleep`, `time.After` and `context.WithTimeout` still
use the shared bubble clock. Use the methods of the clock where these
choices need to be controlled.

A ticker arms itself again when it fires, with a new `ID`. After a long
`Advance` one tick is due, and the next comes at the following multiple of the
interval. As with `time.Ticker`, a tick is lost if nobody read the one before.
A context expires only when its deadline fires. If its parent on the same clock
ends earlier, only the parent has a deadline to fire.

Use `AfterFunc(d, f)` for an elapsed timer. `AtFunc(when, f)` samples the
difference from local wall time atomically at registration. It returns
`(nil, nil)` for an already expired deadline, leaving the caller to apply
the timeout immediately. Later wall adjustments leave pending deadlines
unchanged. For a lease defined by wall time, compare the expiry with
`Now()` on use and explicitly reschedule when the protocol requires it.
Keep callbacks short. A callback waiting on the driver that called Fire
would deadlock.

Record node, incarnation, `ID.Serial` and `ID.Generation` in traces.
Resolve that choice to a live handle from the corresponding clock during
replay. The handle includes a private clock identity so it cannot fire on
a different node or survive a restart. Avoid racing registrations. The
clock serializes access, but Go decides which racing goroutine runs first.

## Teardown

Close sockets, close the node clock and join workers after any partial
startup, crash or divergence. Use `Clock.Done()` or a separate cancellation
path for goroutines waiting on timer channels. Close cancels pending timers
and leaves timer channels open. It ends a `Sleep`, but cancels no context, so
cancel the parent of a node's contexts when it stops. It does not retract delivered ticks or
interrupt a committed callback. A restarted node gets a new clock.
