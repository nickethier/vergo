// Counter whose Add returns the new total: linearizable only if some order of
// the concurrent Adds explains every observed total.
module counter {
  type Event = | Add({ n: int, got: int }) | Hang
  type State = int

  pure val initial: State = 0

  pure def transition(s: State, ev: Event): Set[State] = match ev {
    | Add(a) => if (s + a.n == a.got) Set(s + a.n) else Set()
    | Hang => Set()
  }
}
