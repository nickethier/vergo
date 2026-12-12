module transfer {
  var phase: int
  var a: int
  var b: int
  var reserved: int
  var pending: str -> int
  var committed: str -> bool
  var ok: bool

  pure val maxUint64 = 18446744073709551615
  action init = all {
    phase' = 0, a' = 5, b' = maxUint64 - 3, reserved' = 0,
    pending' = Map(), committed' = Map(), ok' = false,
  }
  action advance = phase' = phase + 1
  action hold(id: str, n: int): bool = {
    val fits = n <= a - reserved and n <= maxUint64 - b - reserved
    all {
      advance, a' = a, b' = b, committed' = committed,
      ok' = fits, reserved' = if (fits) reserved + n else reserved,
      pending' = if (fits) pending.put(id, n) else pending,
    }
  }
  action reserve = hold("a", 2)
  action contend = {
    nondet amount = oneOf(Set(4, 5))
    hold("b", amount)
  }
  action abort = all {
    advance, a' = a, b' = b, committed' = committed,
    reserved' = 0, pending' = Map(), ok' = true,
  }
  action commit = all {
    advance, a' = a - pending.get("a"), b' = b + pending.get("a"),
    reserved' = 0, pending' = Map(), committed' = committed.put("a", true), ok' = true,
  }
  action retry = all {
    advance, a' = a, b' = b, reserved' = reserved,
    pending' = pending, committed' = committed, ok' = false,
  }
  action overflow = hold("overflow", 2)
  action step = any {
    all { phase == 0 or phase == 3, reserve },
    all { phase == 1, contend },
    all { phase == 2, abort },
    all { phase == 4, commit },
    all { phase == 5, retry },
    all { phase == 6, overflow },
  }
}
