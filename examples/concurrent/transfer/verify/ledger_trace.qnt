// Linearizability specification for the transfer ledger, for pkg/trace.
//
// Each recorded call is an event carrying the result the Go caller observed.
// `transition` accepts an event only if the protocol would have returned that
// result in the current state, so a history is linearizable exactly when some
// ordering of overlapping calls explains every result. Balances is a read of
// both pools, which exposes effects (a double debit) that call results hide.
//
// The reservation rules mirror ledger.qnt; the Go tests exercise both.
module ledger_trace {
  type Entry = { amt: int, st: str }
  type State = { a: int, b: int, res: str -> Entry }
  type Event =
    | Reserve({ id: str, n: int, ok: bool })
    | Commit({ id: str, ok: bool })
    | Abort({ id: str, ok: bool })
    | Balances({ a: int, b: int })

  pure val MAX = 18446744073709551615
  pure val INIT_A = 6
  pure val INIT_B = 0

  pure val initial: State = { a: INIT_A, b: INIT_B, res: Map() }

  pure def status(s: State, id: str): str =
    if (s.res.keys().contains(id)) s.res.get(id).st else "none"

  pure def reservedTotal(s: State): int =
    s.res.keys().fold(0, (acc, id) => if (s.res.get(id).st == "pending") acc + s.res.get(id).amt else acc)

  pure def admits(s: State, id: str, n: int): bool = {
    val reserved = reservedTotal(s)
    and {
      status(s, id) == "none",
      n > 0,
      n <= s.a - reserved,
      n <= MAX - s.b - reserved,
    }
  }

  pure def settle(s: State, id: str, st: str): State =
    { ...s, res: s.res.put(id, { amt: s.res.get(id).amt, st: st }) }

  // The state after a successful Commit or Abort, and Set() if the protocol
  // would have answered otherwise.
  pure def commit(s: State, id: str, ok: bool): Set[State] = {
    val st = status(s, id)
    if (st == "pending")
      if (ok) {
        val amt = s.res.get(id).amt
        Set({ ...settle(s, id, "committed"), a: s.a - amt, b: s.b + amt })
      } else Set()
    else if (st == "committed") (if (ok) Set(s) else Set())
    else (if (ok) Set() else Set(s))
  }

  pure def abort(s: State, id: str, ok: bool): Set[State] = {
    val st = status(s, id)
    if (st == "pending") (if (ok) Set(settle(s, id, "aborted")) else Set())
    else if (st == "aborted") (if (ok) Set(s) else Set())
    else (if (ok) Set() else Set(s))
  }

  pure def transition(s: State, ev: Event): Set[State] = match ev {
    | Reserve(r) =>
        if (admits(s, r.id, r.n) != r.ok) Set()
        else if (r.ok) Set({ ...s, res: s.res.put(r.id, { amt: r.n, st: "pending" }) })
        else Set(s)
    | Commit(c) => commit(s, c.id, c.ok)
    | Abort(c) => abort(s, c.id, c.ok)
    | Balances(x) => if (s.a == x.a and s.b == x.b) Set(s) else Set()
  }
}
