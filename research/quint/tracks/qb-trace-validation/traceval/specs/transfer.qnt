// C1 transfer: two-phase Reserve/Commit/Abort ledger over Move(Pool, n).
// Linearization point of every call is atomic (the ledger mutex).
module transfer {
  type Pool = { a: int, b: int }
  type State = { pool: Pool, reserved: int, pending: str -> int, committed: Set[str] }
  type Event =
    | Reset(State)                       // a fresh ledger (sequential barrier)
    | Reserve((str, int, bool))          // id, amount, result
    | Commit((str, bool))
    | Abort((str, bool))
    | Snapshot(State)                    // observed Snapshot(): must equal spec state

  pure val maxUint64 = 18446744073709551615
  pure def amount(s: State, id: str): int = if (s.pending.keys().contains(id)) s.pending.get(id) else 0
  pure def without(m: str -> int, id: str): str -> int =
    m.keys().exclude(Set(id)).mapBy(k => m.get(k))

  pure def transition(s: State, ev: Event): Set[State] = match ev {
    | Reset(fresh) => Set(fresh)
    | Reserve(p) => {
      val id = p._1
      val n = p._2
      val prev = amount(s, id)
      val fits = n <= s.pool.a - s.reserved and n <= maxUint64 - s.pool.b - s.reserved
      val inserted = prev == 0 and not(s.committed.contains(id)) and fits
      val accepted = id != "" and n > 0 and (prev == n or inserted)
      if (p._3 != accepted) Set()
      else if (inserted and accepted)
        Set({ ...s, reserved: s.reserved + n, pending: s.pending.put(id, n) })
      else Set(s)
    }
    | Commit(p) => {
      val n = amount(s, p._1)
      // The kernel is Move: it refuses when A < n or B + n overflows uint64.
      val accepted = n > 0 and n <= s.pool.a and n <= maxUint64 - s.pool.b
      if (p._2 != accepted) Set()
      else if (accepted)
        Set({ pool: { a: s.pool.a - n, b: s.pool.b + n }, reserved: s.reserved - n,
              pending: s.pending.without(p._1), committed: s.committed.union(Set(p._1)) })
      else Set(s)
    }
    | Abort(p) => {
      val n = amount(s, p._1)
      if (p._2 != (n > 0)) Set()
      else if (n > 0) Set({ ...s, reserved: s.reserved - n, pending: s.pending.without(p._1) })
      else Set(s)
    }
    | Snapshot(obs) => if (obs == s) Set(s) else Set()
  }

  pure val initial: State = { pool: { a: 0, b: 0 }, reserved: 0, pending: Map(), committed: Set() }
}
