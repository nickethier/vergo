// Copied from Vergo with vergo model add fencing. You can change it.
// One authoritative issuer serializes grants. Persist its epoch before
// publishing a lease and the resource's highest token before acknowledging.
// Time is the issuer's monotonic time in integer ticks.
module fencing {
  type Lease = { owner: str, epoch: int, until: int }
  pure val vacant: Lease = { owner: "", epoch: 0, until: 0 }

  pure def canGrant(l: Lease, who: str, now: int, ttl: int): bool =
    who != "" and now >= l.until and ttl > 0

  pure def grant(l: Lease, who: str, now: int, ttl: int): Lease =
    if (canGrant(l, who, now, ttl))
      { owner: who, epoch: l.epoch + 1, until: now + ttl }
    else l

  // A holder must still possess the current, unexpired grant. A resource
  // seeing only tokens can reject old epochs only after seeing a newer one.
  pure def holds(l: Lease, who: str, token: int, now: int): bool =
    token > 0 and l.owner == who and l.epoch == token and now < l.until
  pure def accepts(highest: int, token: int): bool =
    token > 0 and token >= highest
  pure def fence(highest: int, token: int): int =
    if (accepts(highest, token)) token else highest
}
