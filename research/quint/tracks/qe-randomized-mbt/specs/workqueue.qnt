// C2 workqueue: unscripted randomized model (capacity 1, one worker).
// Every step picks submit / cancelPending / finishWorker / closeStart at random;
// there is no phase counter. Each action is "run to quiescence": after it the
// model applies every internal transition the Go runtime would take before all
// goroutines block (worker pulls, blocked senders unblock, Close returns), which
// is exactly what synctest.Wait() waits for in the driver.
module workqueue_core {
  pure val W = 1
  pure val CAP = 1
  pure val MAXATT = 8
  pure val ids = Set("a", "b", "c", "d")

  // status: pending (blocked on full buffer) | accepted | canceled | duplicate | closed
  type Attempt = { id: str, status: str }
  type Q = {
    attempts: List[Attempt],
    queue: List[str],       // buffered channel contents (hidden: Go only exposes len)
    inFlight: List[str],
    accepted: Set[str],
    completed: str -> int,
    closed: bool,
    closeReturned: bool,
  }

  var attempts: List[Attempt]
  var queue: List[str]
  var queued: int
  var inFlight: List[str]
  var accepted: Set[str]
  var completed: str -> int
  var closed: bool
  var closeReturned: bool

  def cur: Q = {
    attempts: attempts, queue: queue, inFlight: inFlight, accepted: accepted,
    completed: completed, closed: closed, closeReturned: closeReturned,
  }

  action load(s: Q): bool = all {
    attempts' = s.attempts, queue' = s.queue, queued' = s.queue.length(),
    inFlight' = s.inFlight, accepted' = s.accepted, completed' = s.completed,
    closed' = s.closed, closeReturned' = s.closeReturned,
  }

  action init = load({
    attempts: [], queue: [], inFlight: [], accepted: Set(), completed: Map(),
    closed: false, closeReturned: false,
  })

  pure def hasStatus(l: List[Attempt], st: str): bool = l.indices().exists(i => l[i].status == st)

  // Submit's dedupe set: ids of attempts that are pending or accepted.
  // Cancel and Close roll the id back out of the set.
  pure def isSeen(s: Q, id: str): bool =
    s.attempts.indices().exists(i =>
      s.attempts[i].id == id and (s.attempts[i].status == "pending" or s.attempts[i].status == "accepted"))

  // Go channel send queues are FIFO, so the first pending attempt unblocks first.
  pure def firstPending(s: Q): int =
    s.attempts.indices().filter(i => s.attempts[i].status == "pending")
      .fold(-1, (m, i) => if (m == -1 or i < m) i else m)

  pure def settle1(s: Q): Q = {
    val p = firstPending(s)
    if (s.inFlight.length() < W and s.queue.length() > 0)
      { ...s, inFlight: s.inFlight.append(s.queue.head()), queue: s.queue.tail() }
    else if (s.queue.length() < CAP and p >= 0)
      {
        ...s,
        attempts: s.attempts.replaceAt(p, { id: s.attempts[p].id, status: "accepted" }),
        queue: s.queue.append(s.attempts[p].id),
        accepted: s.accepted.union(Set(s.attempts[p].id)),
      }
    else if (s.closed and not(s.closeReturned) and s.queue.length() == 0 and s.inFlight.length() == 0)
      { ...s, closeReturned: true }
    else s
  }
  pure def settle(s: Q): Q = range(0, 2 * MAXATT + 4).foldl(s, (acc, _) => settle1(acc))

  action submit = {
    nondet sid = ids.oneOf()
    val status = if (closed) "closed" else if (isSeen(cur, sid)) "duplicate" else "pending"
    all {
      attempts.length() < MAXATT,
      load(settle({ ...cur, attempts: attempts.append({ id: sid, status: status }) })),
    }
  }

  // Cancel the context of any earlier attempt; only a blocked (pending) one reacts.
  action cancelPending = {
    nondet victim = attempts.indices().oneOf()
    val a = attempts[victim]
    load(settle({
      ...cur,
      attempts: attempts.replaceAt(victim, if (a.status == "pending") { id: a.id, status: "canceled" } else a),
    }))
  }

  // Let the running job `fid` return from its process function.
  action finishWorker = {
    nondet fid = inFlight.indices().map(i => inFlight[i]).oneOf()
    load(settle({
      ...cur,
      inFlight: inFlight.select(x => x != fid),
      completed: completed.put(fid, (if (completed.keys().contains(fid)) completed.get(fid) else 0) + 1),
    }))
  }

  // Close(ctx): rejects pending submits, then drains.
  action closeStart = all {
    not(closed),
    load(settle({
      ...cur,
      closed: true,
      attempts: attempts.foldl([], (acc, a) =>
        acc.append(if (a.status == "pending") { id: a.id, status: "closed" } else a)),
    })),
  }

  observation blockedSubmit = hasStatus(attempts, "pending")
  observation canceledWhileBlocked = hasStatus(attempts, "canceled")
  observation duplicateRejected = hasStatus(attempts, "duplicate")
  observation drainedClose = closeReturned and completed.keys().size() > 0
  observation closeWithQueued = closed and not(closeReturned) and queue.length() > 0
}

// Pure uniform choice among every enabled action.
module workqueue {
  import workqueue_core.*
  action step = any { submit, cancelPending, finishWorker, closeStart }
}

// Same actions with semantic enabling guards only (no phase counter, no script):
// cancel only targets a blocked submit and Close is only called after real load.
module workqueue_guarded {
  import workqueue_core.*
  action step = any {
    submit,
    all { hasStatus(attempts, "pending"), cancelPending },
    finishWorker,
    all { attempts.length() >= 5, closeStart },
  }
}
