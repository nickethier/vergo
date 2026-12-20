// Two TURN clients, each with one authenticated Allocate transaction.
// The two challenge exchanges in Reset consumed packet IDs 1 through 4.
// Client numbers start at 1. A zero deadline means no outstanding read.
module pilot {
  type Packet = { id: int, client: int, reply: bool }
  pure val clients = Set(1, 2)
  var packets: Set[Packet]
  var nextID: int
  var now: int
  var attempts: List[int]
  var deadlines: List[int]
  var success: Set[int]
  var failed: Set[int]
  var allocated: Set[int]
  var replyWon: bool
  var timeoutWon: bool

  action init = all {
    packets' = Set(), nextID' = 5, now' = 0,
    attempts' = [0, 0], deadlines' = [0, 0],
    success' = Set(), failed' = Set(), allocated' = Set(),
    replyWon' = false, timeoutWon' = false,
  }

  val started = attempts.nth(1) > 0
  val active = clients.filter(c => deadlines.nth(c - 1) > 0)
  val due = active.filter(c => deadlines.nth(c - 1) == now)
  val ids = packets.map(p => p.id)
  def request(c: int): Packet = { id: nextID, client: c, reply: false }
  action keepRaces = all { replyWon' = replyWon, timeoutWon' = timeoutWon }
  action keepClients = all {
    attempts' = attempts, deadlines' = deadlines, success' = success, failed' = failed,
  }

  // Force overlap. Both requests must be in flight before the first
  // delivery or tick. Later, either can overtake the other.
  action start = {
    nondet client = (if (attempts.nth(0) == 0) Set(1) else Set(2)).oneOf()
    all {
      not(started), now' = now, keepRaces,
      packets' = packets.union(Set(request(client))), nextID' = nextID + 1,
      attempts' = attempts.replaceAt(client - 1, 1),
      deadlines' = deadlines.replaceAt(client - 1, now + 1),
      success' = success, failed' = failed, allocated' = allocated,
    }
  }

  action drop = {
    nondet id = ids.oneOf()
    all {
      started, packets' = packets.filter(p => p.id != id), nextID' = nextID,
      allocated' = allocated, now' = now, keepClients, keepRaces,
    }
  }

  // Receiving a repeated request returns the cached success for the same
  // transaction. A late reply cannot change a terminal client outcome.
  action deliver = {
    nondet id = ids.oneOf()
    val p = packets.map(q => (q.id, q)).setToMap().get(id)
    val rest = packets.filter(q => q.id != id)
    val response = { id: nextID, client: p.client, reply: true }
    val wins = p.reply and active.contains(p.client)
    all {
      started, now' = now, attempts' = attempts, failed' = failed,
      packets' = if (p.reply) rest else rest.union(Set(response)),
      nextID' = if (p.reply) nextID else nextID + 1,
      allocated' = if (p.reply) allocated else allocated.union(Set(p.client)),
      deadlines' = if (wins) deadlines.replaceAt(p.client - 1, 0) else deadlines,
      success' = if (wins) success.union(Set(p.client)) else success,
      replyWon' = (replyWon or (p.reply and due.contains(p.client))),
      timeoutWon' = timeoutWon,
    }
  }

  // Advancing makes a timer eligible. Firing it is a separate action.
  action tick = all {
    started, active.size() > 0, due == Set(), now' = now + 1,
    packets' = packets, nextID' = nextID, allocated' = allocated,
    keepClients, keepRaces,
  }

  action timeout = {
    nondet client = due.oneOf()
    val i = client - 1
    val retry = attempts.nth(i) == 1
    all {
      started, now' = now, success' = success, allocated' = allocated,
      packets' = if (retry) packets.union(Set(request(client))) else packets,
      nextID' = if (retry) nextID + 1 else nextID,
      attempts' = if (retry) attempts.replaceAt(i, 2) else attempts,
      deadlines' = deadlines.replaceAt(i, if (retry) now + 1 else 0),
      failed' = if (retry) failed else failed.union(Set(client)),
      timeoutWon' = (timeoutWon or packets.exists(p => p.reply and p.client == client)),
      replyWon' = replyWon,
    }
  }

  action stutter = all {
    started, active == Set(), packets == Set(), now' = now,
    packets' = packets, nextID' = nextID, allocated' = allocated,
    keepClients, keepRaces,
  }
  action step = any { start, deliver, tick, timeout, drop, stutter }

  val safe = and {
    success.subseteq(allocated), allocated.subseteq(clients), failed.subseteq(clients),
    success.intersect(failed) == Set(),
    clients.forall(c => {
      val n = attempts.nth(c - 1)
      val d = deadlines.nth(c - 1)
      and {
        n >= 0, n <= 2, failed.contains(c) implies (n == 2 and now == 2),
        (n > 0 and d == 0) == (success.contains(c) or failed.contains(c)),
        d == 0 or (d == n and now <= d),
      }
    }),
    now >= 0, now <= 2, ids.size() == packets.size(), packets.size() <= 4,
    packets.forall(p => and {
      p.id >= 5, p.id < nextID, clients.contains(p.client),
      p.reply implies allocated.contains(p.client),
    }),
  }

  observation replyFirst = replyWon
  observation timeoutFirst = timeoutWon
  observation bothSucceeded = success == clients
  observation failedAfterAllocation = failed.intersect(allocated).size() > 0
}
