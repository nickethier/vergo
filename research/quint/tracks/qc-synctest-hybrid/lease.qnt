module lease {
  // One owner reacquires with a new token. Keep the expired lease internally,
  // but project only live leases, just as Snapshot does.
  type Lease = { token: int, expiry: int }
  type Store = { maxToken: int, value: int }
  type Command = { kind: str, token: int, ttl: int, value: int }
  type Result = { ok: bool, token: int, expiry: int }
  pure val noLease = { token: 0, expiry: 0 }
  pure val noResult = { ok: false, token: 0, expiry: 0 }
  pure def cmd(kind: str, token: int, ttl: int, value: int): Command = { kind: kind, token: token, ttl: ttl, value: value }
  pure val initCommand = cmd("init", 0, 0, 0)
  pure val commands = List(
    cmd("acquire", 0, 2, 0), cmd("tick", 0, 2, 0),
    cmd("expiredRenew", 1, 2, 0), cmd("acquire", 0, 2, 0),
    cmd("write", 2, 0, 22), cmd("staleWrite", 1, 0, 11),
    cmd("staleRenew", 1, 2, 0), cmd("staleRelease", 1, 0, 0))

  type View = { now: int, active: int, next: int, storeToken: int, storeValue: int, owner: str, hasStore: bool, result: Result }
  var clock: int
  var current: Lease
  var issued: int
  var store: Store
  var index: int
  var frame: { label: str, input: Command, want: View }

  pure def live(now, l) = l.token != 0 and now < l.expiry
  pure def view(now: int, l: Lease, count: int, s: Store, result: Result): View = {
    now: now, active: if (live(now, l)) l.token else 0,
    next: count, storeToken: s.maxToken, storeValue: s.value,
    owner: if (live(now, l)) "a" else "", hasStore: s.maxToken != 0, result: result,
  }
  action init = all {
    clock' = 0, current' = noLease, issued' = 0,
    store' = { maxToken: 0, value: 0 }, index' = 0,
    frame' = { label: "init", input: initCommand,
      want: view(0, noLease, 0, { maxToken: 0, value: 0 }, noResult) },
  }
  action step = {
    val c = commands[index]
    val acquire = c.kind == "acquire" and not(live(clock, current))
    val renew = Set("expiredRenew", "staleRenew").contains(c.kind) and
      live(clock, current) and current.token == c.token
    val release = c.kind == "staleRelease" and current.token == c.token
    val write = Set("write", "staleWrite").contains(c.kind) and c.token >= store.maxToken
    val now = clock + (if (c.kind == "tick") c.ttl else 0)
    val count = if (acquire) issued + 1 else issued
    val l = if (acquire or renew) { token: if (acquire) count else current.token, expiry: now + c.ttl }
      else if (release) noLease else current
    val s = if (write) { maxToken: c.token, value: c.value } else store
    val result = { ok: acquire or renew or release or write,
      token: if (acquire or renew) l.token else 0,
      expiry: if (acquire or renew) l.expiry else 0 }
    all {
      index < commands.length(), index' = index + 1,
      clock' = now, issued' = count, current' = l, store' = s,
      frame' = { label: c.kind, input: c, want: view(now, l, count, s, result) },
    }
  }
}
