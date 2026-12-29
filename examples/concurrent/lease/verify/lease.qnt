// Single-node TTL lease with fencing tokens.
//
// Time is a count of ticks. A lease is valid while now < expiry. Clients keep
// the token they were last granted in `held`, even after it expires, which is
// how a stale client can still attempt a write or a renew.
//
// Attempts by a client that believes it holds the lease either succeed or leave
// the coordinator unchanged, so the model also covers rejected operations.
module lease {
  pure val CLIENTS = Set("a", "b")
  pure val TTL = 3

  var now: int
  var holder: str            // "" when released or never acquired
  var expiry: int
  var token: int             // last token issued
  var held: str -> int       // token each client believes it holds; 0 = none
  var storeToken: int        // fence: newest token the store accepted
  var storeVal: int
  var log: List[int]         // token of every accepted write, in order
  var rejected: int          // writes the fence turned away

  action init = all {
    now' = 0,
    holder' = "",
    expiry' = 0,
    token' = 0,
    held' = CLIENTS.mapBy(c => 0),
    storeToken' = 0,
    storeVal' = 0,
    log' = List(),
    rejected' = 0,
  }

  val believers = CLIENTS.filter(c => held.get(c) > 0)

  // Acquire is only attempted when the lease is free or expired.
  action acquire = {
    nondet acquirer = CLIENTS.oneOf()
    all {
      holder == "" or now >= expiry,
      token' = token + 1,
      holder' = acquirer,
      expiry' = now + TTL,
      held' = held.set(acquirer, token + 1),
      now' = now,
      storeToken' = storeToken,
      storeVal' = storeVal,
      log' = log,
      rejected' = rejected,
    }
  }

  action renew = {
    nondet renewer = believers.oneOf()
    if (holder == renewer and held.get(renewer) == token and now < expiry) all {
      expiry' = now + TTL,
      now' = now,
      holder' = holder,
      token' = token,
      held' = held,
      storeToken' = storeToken,
      storeVal' = storeVal,
      log' = log,
      rejected' = rejected,
    } else unchanged
  }

  // Release frees the lease only for its holder; either way the client forgets its token.
  action release = {
    nondet releaser = believers.oneOf()
    all {
      holder' = if (holder == releaser and held.get(releaser) == token) "" else holder,
      held' = held.set(releaser, 0),
      now' = now,
      expiry' = expiry,
      token' = token,
      storeToken' = storeToken,
      storeVal' = storeVal,
      log' = log,
      rejected' = rejected,
    }
  }

  // The fence accepts a token at least as new as the newest accepted one.
  action write = {
    nondet writer = believers.oneOf()
    nondet value = 1.to(3).oneOf()
    val t = held.get(writer)
    if (t >= storeToken) all {
      storeToken' = t,
      storeVal' = value,
      log' = log.append(t),
      rejected' = rejected,
      now' = now,
      holder' = holder,
      expiry' = expiry,
      token' = token,
      held' = held,
    } else all {
      rejected' = rejected + 1,
      now' = now,
      holder' = holder,
      expiry' = expiry,
      token' = token,
      held' = held,
      storeToken' = storeToken,
      storeVal' = storeVal,
      log' = log,
    }
  }

  action tick = {
    nondet dt = 1.to(2).oneOf()
    all {
      now' = now + dt,
      holder' = holder,
      expiry' = expiry,
      token' = token,
      held' = held,
      storeToken' = storeToken,
      storeVal' = storeVal,
      log' = log,
      rejected' = rejected,
    }
  }

  action unchanged = all {
    now' = now,
    holder' = holder,
    expiry' = expiry,
    token' = token,
    held' = held,
    storeToken' = storeToken,
    storeVal' = storeVal,
    log' = log,
    rejected' = rejected,
  }

  action step = any { acquire, renew, release, write, tick }

  // At most one client holds an unexpired lease under the current token.
  val validHolders = CLIENTS.filter(c => holder == c and held.get(c) == token and now < expiry)
  val mutualExclusion = validHolders.size() <= 1

  // Tokens are issued once each, never run ahead of the counter, and are never reused.
  val monotonicToken = and {
    CLIENTS.forall(c => held.get(c) <= token),
    storeToken <= token,
    CLIENTS.forall(a => CLIENTS.forall(b => a == b or held.get(a) == 0 or held.get(a) != held.get(b))),
  }

  // The store never accepted a token older than one it had already accepted.
  val fencedStore = and {
    log.indices().forall(i => i == 0 or log.nth(i - 1) <= log.nth(i)),
    if (log.length() == 0) storeToken == 0 else log.nth(log.length() - 1) == storeToken,
  }

  val safe = mutualExclusion and monotonicToken and fencedStore

  // Behaviors a useful run must reach; see `vergo model sim -observe`.
  observation leaseExpired = holder != "" and now >= expiry
  observation tokenReissued = token >= 2
  observation multiTokenWrites = log.length() >= 2 and log.nth(0) != log.nth(log.length() - 1)
  observation staleWriteRejected = rejected > 0
}
