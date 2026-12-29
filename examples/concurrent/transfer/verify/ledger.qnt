// Two-phase ledger protocol: reserve funds in A, then commit them to B or abort.
//
// Reservation ids are single use. Commit and Abort are idempotent: repeating the
// call that settled a reservation succeeds and changes nothing. A reservation
// is admitted only if A can fund all pending reservations and B can still hold
// them once committed, so Commit never meets the overflow case that Layer 1
// proves the Go kernel handles.
//
// `retries` is bookkeeping for the observations; the Go conformance harness
// does not compare it.
module ledger {
  pure val IDS = Set("r1", "r2", "r3", "r4")
  pure val MAX = 18446744073709551615
  pure val INIT_A = 6
  pure val INIT_B = 0

  var poolA: int
  var poolB: int
  var status: str -> str   // "none", "pending", "committed" or "aborted"
  var amount: str -> int   // amount reserved under each id; 0 until reserved
  var retries: int         // settled reservations settled again the same way

  action init = all {
    poolA' = INIT_A,
    poolB' = INIT_B,
    status' = IDS.mapBy(id => "none"),
    amount' = IDS.mapBy(id => 0),
    retries' = 0,
  }

  val reserved = IDS.fold(0, (acc, id) => if (status.get(id) == "pending") acc + amount.get(id) else acc)
  val committed = IDS.fold(0, (acc, id) => if (status.get(id) == "committed") acc + amount.get(id) else acc)

  action unchanged = all {
    poolA' = poolA,
    poolB' = poolB,
    status' = status,
    amount' = amount,
    retries' = retries,
  }

  action reserve = {
    nondet id = IDS.oneOf()
    nondet n = 0.to(3).oneOf()
    if (status.get(id) == "none" and n > 0 and n <= poolA - reserved and n <= MAX - poolB - reserved) all {
      status' = status.set(id, "pending"),
      amount' = amount.set(id, n),
      poolA' = poolA,
      poolB' = poolB,
      retries' = retries,
    } else unchanged
  }

  action commit = {
    nondet id = IDS.oneOf()
    if (status.get(id) == "pending") all {
      poolA' = poolA - amount.get(id),
      poolB' = poolB + amount.get(id),
      status' = status.set(id, "committed"),
      amount' = amount,
      retries' = retries,
    } else if (status.get(id) == "committed") all {
      poolA' = poolA,
      poolB' = poolB,
      status' = status,
      amount' = amount,
      retries' = retries + 1,
    } else unchanged
  }

  action abort = {
    nondet id = IDS.oneOf()
    if (status.get(id) == "pending") all {
      status' = status.set(id, "aborted"),
      poolA' = poolA,
      poolB' = poolB,
      amount' = amount,
      retries' = retries,
    } else if (status.get(id) == "aborted") all {
      poolA' = poolA,
      poolB' = poolB,
      status' = status,
      amount' = amount,
      retries' = retries + 1,
    } else unchanged
  }

  action step = any { reserve, commit, abort }

  // Funds are neither created nor destroyed.
  val conservation = poolA + poolB == INIT_A + INIT_B
  val nonNegative = poolA >= 0 and poolB >= 0
  // Pending reservations are always fully funded.
  val funded = reserved <= poolA
  // Each committed reservation moved its amount exactly once.
  val commitOnce = and {
    poolB - INIT_B == committed,
    INIT_A - poolA == committed,
  }

  val safe = conservation and nonNegative and funded and commitOnce

  // Behaviors a useful run must reach; see `vergo model sim -observe`.
  observation committedTransfer = committed > 0
  observation abortedReservation = IDS.exists(id => status.get(id) == "aborted")
  observation idempotentRetry = retries > 0
  observation fullUtilization = reserved == poolA
}
