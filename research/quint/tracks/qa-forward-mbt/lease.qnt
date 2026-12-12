module lease {
  var phase: int
  var hasActive: bool
  var activeOwner: str
  var activeToken: int
  var nextToken: int
  var storeHasValue: bool
  var storeValue: int
  var storeMaxToken: int
  var ok: bool

  action init = all {
    phase' = 0, hasActive' = false, activeOwner' = "", activeToken' = 0,
    nextToken' = 0, storeHasValue' = false, storeValue' = 0, storeMaxToken' = 0, ok' = false,
  }
  action advance = phase' = phase + 1
  action keepStore = all {
    storeHasValue' = storeHasValue, storeValue' = storeValue, storeMaxToken' = storeMaxToken,
  }
  action keepLease = all {
    hasActive' = hasActive, activeOwner' = activeOwner, activeToken' = activeToken, nextToken' = nextToken,
  }
  action grant(visible: bool): bool = all {
    advance, keepStore, ok' = true, nextToken' = nextToken + 1,
    hasActive' = visible, activeOwner' = if (visible) "alice" else "",
    activeToken' = if (visible) nextToken + 1 else 0,
  }
  action acquire = grant(true)
  action reacquire = grant(true)
  // A coarse state transition: grant, then observe after the returned deadline.
  action expire = grant(false)
  action release = all {
    advance, keepStore, ok' = true, hasActive' = false,
    activeOwner' = "", activeToken' = 0, nextToken' = nextToken,
  }
  action renew = all { advance, keepLease, keepStore, ok' = true }
  action refused = all { advance, keepLease, keepStore, ok' = false }
  action expiredRenew = refused
  action wrongRenew = refused
  action staleRelease = refused
  action staleWrite = refused
  action write = {
    nondet value = oneOf(Set(21, 42))
    all {
      advance, keepLease, ok' = true,
      storeHasValue' = true, storeValue' = value, storeMaxToken' = activeToken,
    }
  }
  action fenceStep = any {
    all { phase == 0, acquire }, all { phase == 1, renew },
    all { phase == 2, release }, all { phase == 3, reacquire },
    all { phase == 4, write }, all { phase == 5, staleWrite },
  }
  action expiryStep = any { all { phase == 0, expire }, all { phase == 1, expiredRenew } }
  action wrongTokenStep = any { all { phase == 0, acquire }, all { phase == 1, wrongRenew } }
  action releaseStep = any {
    all { phase == 0, acquire }, all { phase == 1, release },
    all { phase == 2, reacquire }, all { phase == 3, staleRelease },
  }
}
