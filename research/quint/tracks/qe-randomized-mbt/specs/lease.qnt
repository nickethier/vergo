// C3 lease: unscripted randomized model on a virtual clock. Every step picks
// acquire / renew / release / write / tick with random owners, TTLs, values and
// tokens; tokens are drawn from 0..nextToken+1, so stale, current, unissued and
// zero tokens all occur. `now` is virtual seconds since the synctest bubble began.
module lease {
  type Held = { has: bool, owner: str, token: int, expires: int }

  var now: int
  var held: Held           // hidden: the coordinator keeps an expired lease until replaced
  var hasActive: bool      // observable: held and unexpired at `now`
  var activeOwner: str
  var activeToken: int
  var nextToken: int
  var storeHasValue: bool
  var storeValue: int
  var storeMaxToken: int
  var ok: bool

  pure val owners = Set("a", "b", "c")
  pure val ttls = Set(1, 2, 3)
  pure val ticks = Set(1, 2, 3)
  pure val values = Set(10, 20, 30)

  pure def visible(h: Held, n: int): bool = h.has and n < h.expires

  // Recompute the derived observable view from (now, held) and set the result.
  action load(n: int, h: Held, nt: int, sHas: bool, sVal: int, sMax: int, r: bool): bool = all {
    now' = n, held' = h, nextToken' = nt,
    hasActive' = visible(h, n),
    activeOwner' = if (visible(h, n)) h.owner else "",
    activeToken' = if (visible(h, n)) h.token else 0,
    storeHasValue' = sHas, storeValue' = sVal, storeMaxToken' = sMax, ok' = r,
  }

  action init = load(0, { has: false, owner: "", token: 0, expires: 0 }, 0, false, 0, 0, false)

  action acquire = {
    nondet owner = owners.oneOf()
    nondet ttl = ttls.oneOf()
    if (visible(held, now))
      load(now, held, nextToken, storeHasValue, storeValue, storeMaxToken, false)
    else
      load(now, { has: true, owner: owner, token: nextToken + 1, expires: now + ttl },
        nextToken + 1, storeHasValue, storeValue, storeMaxToken, true)
  }

  action renew = {
    nondet rOwner = owners.oneOf()
    nondet rToken = 0.to(nextToken + 1).oneOf()
    nondet rTtl = ttls.oneOf()
    if (rToken != 0 and visible(held, now) and held.owner == rOwner and held.token == rToken)
      load(now, { ...held, expires: now + rTtl }, nextToken, storeHasValue, storeValue, storeMaxToken, true)
    else
      load(now, held, nextToken, storeHasValue, storeValue, storeMaxToken, false)
  }

  action release = {
    nondet lOwner = owners.oneOf()
    nondet lToken = 0.to(nextToken + 1).oneOf()
    if (lToken != 0 and held.has and held.owner == lOwner and held.token == lToken)
      load(now, { ...held, has: false }, nextToken, storeHasValue, storeValue, storeMaxToken, true)
    else
      load(now, held, nextToken, storeHasValue, storeValue, storeMaxToken, false)
  }

  action write = {
    nondet wToken = 0.to(nextToken + 1).oneOf()
    nondet wValue = values.oneOf()
    if (wToken != 0 and wToken >= storeMaxToken)
      load(now, held, nextToken, true, wValue, wToken, true)
    else
      load(now, held, nextToken, storeHasValue, storeValue, storeMaxToken, false)
  }

  action tick = {
    nondet dt = ticks.oneOf()
    load(now + dt, held, nextToken, storeHasValue, storeValue, storeMaxToken, true)
  }

  action step = any { acquire, renew, release, write, tick }

  observation leaseExpired = held.has and not(visible(held, now))
  observation fencedWriteRejected = not(ok) and storeMaxToken > 0 and nextToken > storeMaxToken
  observation reacquired = nextToken >= 2
  observation staleWriteAfterNewer = storeMaxToken >= 2
}
