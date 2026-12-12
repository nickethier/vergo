// C2 workqueue: bounded dispatcher with dedup, cancellation and draining Close.
//
// The Go code is observed from outside, so the spec is written over what a
// wrapper can see: Submit/Close calls and Start/Finish hook callbacks emitted
// from the user's process function. Close is split into two atomic events
// because Submit may observe "closed" while Close is still draining:
//   CloseBegin  the dispatcher stops accepting (may linearize anywhere in the call)
//   CloseDone   Close returned nil, so everything accepted has finished
module queue {
  type State = { capacity: int, closed: bool, queued: Set[str], running: Set[str], done: str -> int }
  type Snap = { closed: bool, accepted: Set[str], inFlight: str -> int, completed: str -> int, queued: int }
  type Event =
    | Reset(int)                       // fresh dispatcher with this channel capacity
    | Submit((str, str, bool))         // job id, result, ctx already canceled at call time
    | Start(str)                       // process() entered
    | Finish(str)                      // process() about to return
    | CloseBegin
    | CloseDone
    | Snapshot(Snap)

  pure val initial: State = { capacity: 0, closed: false, queued: Set(), running: Set(), done: Map() }
  pure def accepted(s: State, id: str): bool =
    s.queued.contains(id) or s.running.contains(id) or s.done.keys().contains(id)

  pure def transition(s: State, ev: Event): Set[State] = match ev {
    | Reset(capacity) => Set({ ...initial, capacity: capacity })
    | Submit(p) => {
      val id = p._1
      val res = p._2
      val precanceled = p._3
      val fresh = not(s.closed) and not(accepted(s, id))
      if (res == "closed") { if (s.closed) Set(s) else Set() }
      else if (res == "duplicate") { if (not(s.closed) and accepted(s, id)) Set(s) else Set() }
      else if (res == "ok") {
        // Clean Submit honours an already-canceled ctx even when the buffer has room.
        if (fresh and not(precanceled)) Set({ ...s, queued: s.queued.union(Set(id)) }) else Set()
      }
      else if (res == "canceled") {
        // Cancellation is only legitimate if it was already pending or the buffer was full.
        if (fresh and (precanceled or s.queued.size() >= s.capacity)) Set(s) else Set()
      }
      // "pending" (still blocked after cancellation + grace period) or anything else.
      else Set()
    }
    | Start(id) =>
      if (s.queued.contains(id)) Set({ ...s, queued: s.queued.exclude(Set(id)), running: s.running.union(Set(id)) })
      else Set()
    | Finish(id) =>
      if (s.running.contains(id)) {
        val n = if (s.done.keys().contains(id)) s.done.get(id) else 0
        Set({ ...s, running: s.running.exclude(Set(id)), done: s.done.put(id, n + 1) })
      } else Set()
    | CloseBegin => Set({ ...s, closed: true })
    | CloseDone => if (s.closed and s.queued == Set() and s.running == Set()) Set(s) else Set()
    | Snapshot(obs) => {
      val view: Snap = {
        closed: s.closed,
        accepted: s.queued.union(s.running).union(s.done.keys()),
        inFlight: s.running.mapBy(id => 1),
        completed: s.done,
        queued: s.queued.size(),
      }
      if (obs == view) Set(s) else Set()
    }
  }
}
