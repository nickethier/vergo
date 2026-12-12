// C1 transfer: unscripted randomized model. No phase counter, no action script:
// every step picks reserve/commit/abort and its ID/amount uniformly at random.
// `ok` records the boolean the Go call must return.
//
// Two initial-balance domains share one step relation:
//   transfer_bounded: standard small balances 0..5 (cannot reach uint64 overflow)
//   transfer_edge:    additionally seeds B at maxUint64-k (reaches the overflow guard)
module transfer_core {
  var a: int
  var b: int
  var reserved: int
  var pending: str -> int
  var committed: str -> bool
  var ok: bool

  pure val maxUint64 = 18446744073709551615
  pure val ids = Set("a", "b", "c")
  pure val amounts = Set(0, 1, 2, 3, 4, 5, 6)

  // Quint has no map-delete primitive.
  pure def drop(m: str -> int, k: str): str -> int =
    m.keys().exclude(Set(k)).mapBy(x => m.get(x))

  action initWith(a0: int, b0: int): bool = all {
    a' = a0, b' = b0, reserved' = 0,
    pending' = Map(), committed' = Map(), ok' = false,
  }

  action reserve = {
    nondet id = ids.oneOf()
    nondet amount = amounts.oneOf()
    if (pending.keys().contains(id)) all {
      ok' = pending.get(id) == amount,
      a' = a, b' = b, reserved' = reserved, pending' = pending, committed' = committed,
    } else if (committed.keys().contains(id) or amount == 0) all {
      ok' = false,
      a' = a, b' = b, reserved' = reserved, pending' = pending, committed' = committed,
    } else {
      val fits = amount <= a - reserved and b + reserved + amount <= maxUint64
      all {
        ok' = fits,
        pending' = if (fits) pending.put(id, amount) else pending,
        reserved' = if (fits) reserved + amount else reserved,
        a' = a, b' = b, committed' = committed,
      }
    }
  }

  action commit = {
    nondet cid = ids.oneOf()
    if (pending.keys().contains(cid)) all {
      ok' = true,
      a' = a - pending.get(cid), b' = b + pending.get(cid),
      reserved' = reserved - pending.get(cid),
      pending' = drop(pending, cid),
      committed' = committed.put(cid, true),
    } else all {
      ok' = false,
      a' = a, b' = b, reserved' = reserved, pending' = pending, committed' = committed,
    }
  }

  action abort = {
    nondet aid = ids.oneOf()
    if (pending.keys().contains(aid)) all {
      ok' = true,
      reserved' = reserved - pending.get(aid), pending' = drop(pending, aid),
      a' = a, b' = b, committed' = committed,
    } else all {
      ok' = false,
      a' = a, b' = b, reserved' = reserved, pending' = pending, committed' = committed,
    }
  }

  action step = any { reserve, commit, abort }

  // Reachability goals (observation definitions): anti-vacuity.
  observation reserveSucceeded = ok and reserved > 0
  observation committedSomething = committed.keys().size() > 0
  observation rejectedForOverflow = not(ok) and b + reserved > maxUint64 - 6
}

module transfer_bounded {
  import transfer_core.*
  action init = {
    nondet a0 = 0.to(5).oneOf()
    nondet b0 = 0.to(5).oneOf()
    initWith(a0, b0)
  }
}

module transfer_edge {
  import transfer_core.*
  action init = {
    nondet a0 = 0.to(5).oneOf()
    nondet b0 = Set(0, 1, 2, maxUint64 - 6, maxUint64 - 3, maxUint64 - 1, maxUint64).oneOf()
    initWith(a0, b0)
  }
}
