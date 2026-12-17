// One coordinator and one worker, one logical transfer. Apply and AckSent
// share the worker's order. AckReceived and Completed share the coordinator's.
module monitor {
  type Event = RequestSent | RequestReceived | Applied(int) | AckSent | AckReceived | Completed
  type State = { committed: bool, acknowledged: bool, ok: bool }
  pure val initial: State = { committed: false, acknowledged: false, ok: true }
  pure def update(s: State, ev: Event): State =
    match ev {
      | RequestSent => s
      | RequestReceived => s
      | Applied(b) => { ...s, committed: true, ok: s.ok and not(s.committed) and b == 1 }
      | AckSent => { ...s, ok: s.ok and s.committed }
      | AckReceived => { ...s, acknowledged: true }
      | Completed => { ...s, ok: s.ok and s.acknowledged }
    }
  pure def safe(s: State): bool = s.ok
}
