// C3 lease: single exclusive TTL lease with monotonic fencing tokens and a
// fenced store. The Go code reads time.Now() internally, which a wrapper
// cannot observe, so time is abstracted into discrete units: Acquire/Renew carry
// their ttl in units and Advance(d) is recorded only after the test has really
// slept for at least d units. Harnesses keep short leases (1 unit) and long
// leases (thousands of units) so no assertion ever sits near an expiry boundary.
module lease {
  type State = {
    now: int, next: int,
    has: bool, owner: str, token: int, deadline: int,   // `has` stays true after expiry until Release/Acquire
    storeHas: bool, storeValue: int, storeMax: int,
  }
  type Snap = {
    hasActive: bool, activeOwner: str, activeToken: int, nextToken: int,
    storeHasValue: bool, storeValue: int, storeMaxToken: int,
  }
  type Event =
    | Reset
    | Advance(int)
    | Acquire((str, int, int, bool))        // owner, ttl, returned token, ok
    | Renew((str, int, int, int, bool))     // owner, token, ttl, returned token, ok
    | Release((str, int, bool))             // owner, token, ok
    | Write((int, int, bool))               // token, value, ok
    | Snapshot(Snap)

  pure val initial: State = {
    now: 0, next: 0, has: false, owner: "", token: 0, deadline: 0,
    storeHas: false, storeValue: 0, storeMax: 0,
  }

  pure def active(s: State): bool = s.has and s.now < s.deadline

  pure def transition(s: State, ev: Event): Set[State] = match ev {
    | Reset => Set(initial)
    | Advance(d) => Set({ ...s, now: s.now + d })
    | Acquire(p) => {
      val ok = p._1 != "" and p._2 > 0 and not(active(s))
      if (p._4 != ok) Set()
      else if (ok) {
        if (p._3 == s.next + 1)
          Set({ ...s, next: s.next + 1, has: true, owner: p._1, token: s.next + 1, deadline: s.now + p._2 })
        else Set()
      }
      else if (p._3 == 0) Set(s) else Set()
    }
    | Renew(p) => {
      val ok = p._1 != "" and p._2 != 0 and p._3 > 0 and s.has and p._1 == s.owner and p._2 == s.token and s.now < s.deadline
      if (p._5 != ok) Set()
      else if (ok) { if (p._4 == s.token) Set({ ...s, deadline: s.now + p._3 }) else Set() }
      else if (p._4 == 0) Set(s) else Set()
    }
    | Release(p) => {
      // Release does not look at expiry: an expired lease can still be released by its holder.
      val ok = p._1 != "" and p._2 != 0 and s.has and p._1 == s.owner and p._2 == s.token
      if (p._3 != ok) Set()
      else if (ok) Set({ ...s, has: false, owner: "", token: 0, deadline: 0 })
      else Set(s)
    }
    | Write(p) => {
      // Fencing: the store refuses any token older than the newest it has seen.
      val ok = p._1 != 0 and p._1 >= s.storeMax
      if (p._3 != ok) Set()
      else if (ok) Set({ ...s, storeHas: true, storeValue: p._2, storeMax: p._1 })
      else Set(s)
    }
    | Snapshot(obs) => {
      val view: Snap = {
        hasActive: active(s),
        activeOwner: if (active(s)) s.owner else "",
        activeToken: if (active(s)) s.token else 0,
        nextToken: s.next,
        storeHasValue: s.storeHas, storeValue: s.storeValue, storeMaxToken: s.storeMax,
      }
      if (obs == view) Set(s) else Set()
    }
  }
}
