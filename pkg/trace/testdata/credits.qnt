// A negative balance even for a single prefix is a violation.
module credits {
  type State = int
  type Event = | Issue | Redeem
  pure val initial: State = 0
  pure def update(s: State, ev: Event): State = match ev {
    | Issue => s + 1
    | Redeem => s - 1
  }
  pure def safe(s: State): bool = s >= 0
}
