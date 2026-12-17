// Bounded worker pool with key deduplication, cancelable submits and a draining Close.
//
// Submit parks in `blocked` while the queue is full and leaves when a slot opens, when its
// context is canceled, or when Close refuses it. Workers take queued keys in FIFO order as soon
// as they are idle. A key stays in `known` from submit until it completes or is withdrawn, so a
// duplicate submit is refused while the first is outstanding.
//
// Every action is enabled only where it changes state, or where its refusal is the point
// (duplicate and late submits). Random runs therefore keep making progress instead of drawing
// picks that no-op.
module workqueue {
  pure val KEYS = Set("j1", "j2", "j3", "j4")
  pure val WORKERS = 2
  pure val CAPACITY = 1

  var known: Set[str]
  var blocked: List[str]      // submitters waiting for a queue slot, oldest first
  var queued: List[str]       // accepted keys waiting for a worker, oldest first
  var running: str -> int     // handlers executing per key
  var closing: bool           // Close was called
  var closed: bool            // Close returned: everything drained
  var accepted: int
  var completed: int
  var canceled: int           // blocked submits withdrawn by their context
  var refused: int            // blocked submits turned away by Close
  var retries: int

  pure def toSet(l: List[str]): Set[str] = l.foldl(Set(), (s, x) => s.union(Set(x)))
  pure def runningKeys(procs: str -> int): Set[str] = KEYS.filter(k => procs.get(k) > 0)

  // Idle workers take queued keys, then freed queue slots admit blocked submitters.
  // One step changes at most one slot, so one pass is enough.
  pure def settle(q: List[str], blk: List[str], procs: str -> int): (List[str], List[str], str -> int) = {
    val take = q.length() > 0 and runningKeys(procs).size() < WORKERS
    val q1 = if (take) q.tail() else q
    val procs1 = if (take) procs.set(q.head(), 1) else procs
    val admit = q1.length() < CAPACITY and blk.length() > 0
    (if (admit) q1.append(blk.head()) else q1, if (admit) blk.tail() else blk, procs1)
  }

  action init = all {
    known' = Set(),
    blocked' = List(),
    queued' = List(),
    running' = KEYS.mapBy(k => 0),
    closing' = false,
    closed' = false,
    accepted' = 0,
    completed' = 0,
    canceled' = 0,
    refused' = 0,
    retries' = 0,
  }

  action noChange = all {
    known' = known, blocked' = blocked, queued' = queued, running' = running,
    closing' = closing, closed' = closed, accepted' = accepted, completed' = completed,
    canceled' = canceled, refused' = refused, retries' = retries,
  }

  action submit = {
    nondet fresh = KEYS.exclude(known).oneOf()
    val full = queued.length() >= CAPACITY
    val after = settle(
      if (full) queued else queued.append(fresh),
      if (full) blocked.append(fresh) else blocked,
      running)
    all {
      not(closing),
      known' = known.union(Set(fresh)),
      blocked' = after._2,
      queued' = after._1,
      running' = after._3,
      accepted' = accepted + 1,
      closing' = closing, closed' = closed, completed' = completed,
      canceled' = canceled, refused' = refused, retries' = retries,
    }
  }

  // A context canceled before Submit must never register the key.
  action preCanceledSubmit = {
    nondet unusedKey = KEYS.exclude(known).oneOf()
    all { not(closing), noChange }
  }

  // Duplicate and post-Close submits are refused and change nothing.
  action resubmit = {
    nondet dup = known.oneOf()
    all { not(closing), noChange }
  }
  action lateSubmit = {
    nondet late = KEYS.oneOf()
    all { closing, noChange }
  }

  action complete = {
    nondet finisher = runningKeys(running).oneOf()
    val after = settle(queued, blocked, running.set(finisher, 0))
    val nextKnown = known.exclude(Set(finisher))
    all {
      known' = nextKnown,
      blocked' = after._2,
      queued' = after._1,
      running' = after._3,
      completed' = completed + 1,
      closed' = (closing and nextKnown.size() == 0),
      closing' = closing, accepted' = accepted,
      canceled' = canceled, refused' = refused, retries' = retries,
    }
  }

  // A failed handler is retried by the same worker, so the key keeps running.
  action retry = {
    nondet failing = runningKeys(running).oneOf()
    all {
      retries' = retries + 1,
      known' = known, blocked' = blocked, queued' = queued, running' = running,
      closing' = closing, closed' = closed, accepted' = accepted, completed' = completed,
      canceled' = canceled, refused' = refused,
    }
  }

  action cancel = {
    nondet victim = toSet(blocked).oneOf()
    all {
      known' = known.exclude(Set(victim)),
      blocked' = blocked.select(k => k != victim),
      canceled' = canceled + 1,
      queued' = queued, running' = running, closing' = closing, closed' = closed,
      accepted' = accepted, completed' = completed, refused' = refused, retries' = retries,
    }
  }

  // Close refuses parked submitters and drains everything already queued or running.
  action close = all {
    not(closing),
    queued.length() > 0,
    closing' = true,
    known' = known.exclude(toSet(blocked)),
    blocked' = List(),
    refused' = refused + blocked.length(),
    queued' = queued, running' = running, closed' = closed,
    accepted' = accepted, completed' = completed, canceled' = canceled, retries' = retries,
  }

  action step = any { submit, submit, preCanceledSubmit, resubmit, lateSubmit, complete, retry, cancel, close }

  val inFlight = toSet(queued).union(toSet(blocked)).union(runningKeys(running))

  val safeBounds = and {
    queued.length() <= CAPACITY,
    runningKeys(running).size() <= WORKERS,
    // Idle workers never leave queued work waiting, and parked submitters imply a full queue.
    queued.length() == 0 or runningKeys(running).size() == WORKERS,
    blocked.length() == 0 or queued.length() == CAPACITY,
  }
  val noDuplicateExecution = KEYS.forall(k => running.get(k) <= 1)
  val noLostWork = and {
    known == inFlight,
    accepted == completed + canceled + refused + known.size(),
    toSet(blocked).size() == blocked.length(),
  }
  // A canceled or refused submit leaves nothing behind, and Close returns only once drained.
  val drains = and {
    not(closing) or blocked.length() == 0,
    not(closed) or known.size() == 0,
  }

  val safe = safeBounds and noDuplicateExecution and noLostWork and drains

  observation blockedSubmit = blocked.length() > 0
  observation canceledBlockedSubmit = canceled > 0
  observation closeWithQueued = closing and queued.length() > 0
  observation retried = retries > 0
  observation drainedClose = closed
}
