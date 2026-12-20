module positions {
  type State = int
  type Event = | Position(int)
  pure val initial: State = 0
  pure def update(s: State, ev: Event): State = match ev {
    | Position(i) => if (i == s) s + 1 else -1
  }
  pure def safe(s: State): bool = s >= 0
}
