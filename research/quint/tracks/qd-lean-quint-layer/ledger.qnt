module kernels {
  pure val modulus = 18446744073709551616

  pure def move(a: int, b: int, n: int): { a: int, b: int, ok: bool } =
    if (a < n or b + n >= modulus) { a: a, b: b, ok: false }
    else { a: a - n, b: b + n, ok: true }

  pure def moveWrap(a: int, b: int, n: int): { a: int, b: int, ok: bool } =
    if (a < n) { a: a, b: b, ok: false }
    else { a: a - n, b: (b + n) % modulus, ok: true }
}

module ledger {
  import kernels.*
  pure val ids = Set(0, 1)
  pure val amounts = 1.to(5)
  pure val empty = ids.mapBy(_ => 0)

  var s: { a: int, b: int, total: int, held: int,
           pending: int -> int, checked: int -> int, debits: int -> int,
           aborted: bool, retried: bool }

  action init = {
    nondet a = 1.to(5).oneOf()
    nondet b = 0.to(5).oneOf()
    all {
      a + b <= 5,
      s' = { a: a, b: b, total: a + b, held: 0, pending: empty,
             checked: empty, debits: empty, aborted: false, retried: false },
    }
  }

  def eligible(id, n) = and {
    s.pending.get(id) == 0, s.debits.get(id) == 0,
    s.a - s.held >= n, s.b + s.held + n < modulus,
  }

  action reserve(id, n) = all {
    eligible(id, n),
    s' = s.with("held", s.held + n).with("pending", s.pending.set(id, n)),
  }

  action retry(id, n) = all {
    s.pending.get(id) == n,
    s' = s.with("retried", true),
  }

  action commit(id, replayBug) = {
    val n = s.pending.get(id)
    val result = move(s.a, s.b, n)
    all {
      n > 0, result.ok,
      s' = s.with("a", result.a).with("b", result.b)
            .with("held", if (s.held >= n) s.held - n else 0)
            .with("pending", if (replayBug) s.pending else s.pending.set(id, 0))
            .with("debits", s.debits.set(id, s.debits.get(id) + 1)),
    }
  }

  action abort(id) = {
    val n = s.pending.get(id)
    all {
      n > 0,
      s' = s.with("held", (s.held - n + modulus) % modulus)
            .with("pending", s.pending.set(id, 0)).with("aborted", true),
    }
  }

  action checkReserve(id, n) = all {
    eligible(id, n), s.checked.get(id) == 0,
    s' = s.with("checked", s.checked.set(id, n)),
  }

  action publishReserve(id) = {
    val n = s.checked.get(id)
    all {
      n > 0, s.pending.get(id) == 0,
      s' = s.with("checked", s.checked.set(id, 0)).with("held", s.held + n)
            .with("pending", s.pending.set(id, n)),
    }
  }

  action idle = s' = s
  action protocol(lockGap, replayBug) = {
    nondet id = ids.oneOf()
    nondet n = amounts.oneOf()
    any {
      if (lockGap) any { checkReserve(id, n), publishReserve(id) } else reserve(id, n),
      retry(id, n), commit(id, replayBug), abort(id), idle,
    }
  }
  action step = protocol(false, false)
  action lockGapStep = protocol(true, false)
  action doubleCommitStep = protocol(false, true)
  // Disabled protocol hidden behind stuttering: safety holds, useful work never happens.
  action deadStep = idle

  val conservation = s.a + s.b == s.total
  val capacity = s.held >= 0 and s.held <= s.a
  val noReplay = ids.forall(id => s.debits.get(id) <= 1)
  val safe = and {
    s.a >= 0, s.b >= 0, conservation, capacity, noReplay,
    s.held == s.pending.get(0) + s.pending.get(1),
    ids.forall(id => s.debits.get(id) == 0 or s.pending.get(id) == 0),
  }
  val sawReserve = s.held > 0
  val sawCommit = ids.exists(id => s.debits.get(id) > 0)
  val sawAbort = s.aborted
  val sawRetry = s.retried
  val sawFull = s.a > 0 and s.held == s.a
  val sawTwoPending = ids.forall(id => s.pending.get(id) > 0)

}

// Independent finite kernel experiment: all a,b,n in 0..5 (including zero).
module bounded {
  import kernels.*
  var k: { a: int, b: int, n: int }
  action kernelInit = {
    nondet a = 0.to(5).oneOf()
    nondet b = 0.to(5).oneOf()
    nondet n = 0.to(5).oneOf()
    k' = { a: a, b: b, n: n }
  }
  action kernelStep = k' = k
  val sameBoundedKernel = move(k.a, k.b, k.n) == moveWrap(k.a, k.b, k.n)
}
