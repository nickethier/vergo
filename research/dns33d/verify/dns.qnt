// One client sends recursive A/IN questions. DNS transaction 1 always asks
// for fail.test. and transaction 2 for other.test. Retries reuse the tx.
// The model uses rcode 0 for requests only. Each transmission, including
// a duplicate, has a fresh network id independent of the DNS transaction.
module dns {
  type Packet = { id: int, tx: int, rcode: int }
  var packets: Set[Packet]
  var nextID: int
  var failed: int
  var refused: int

  action init = all {
    packets' = Set(), nextID' = 1, failed' = 0, refused' = 0,
  }

  val ids = packets.map(p => p.id)
  def packet(id: int): Packet = packets.map(p => (p.id, p)).setToMap().get(id)
  action unchangedCounts = all { failed' = failed, refused' = refused }

  action query = {
    nondet tx = Set(1, 2).oneOf()
    all {
      packets.size() < 4, unchangedCounts,
      packets' = packets.union(Set({ id: nextID, tx: tx, rcode: 0 })),
      nextID' = nextID + 1,
    }
  }

  action duplicate = {
    nondet id = ids.oneOf()
    val p = packet(id)
    all {
      packets.size() < 4, unchangedCounts,
      packets' = packets.union(Set({ id: nextID, tx: p.tx, rcode: p.rcode })),
      nextID' = nextID + 1,
    }
  }

  action drop = {
    nondet id = ids.oneOf()
    all {
      unchangedCounts, nextID' = nextID,
      packets' = packets.filter(p => p.id != id),
    }
  }

  // Deliver any pending packet, allowing overtaking in either direction.
  // A request runs the server to quiescence and enqueues its reply. Count
  // replies at the client only, including every delivered duplicate.
  action deliver = {
    nondet id = ids.oneOf()
    val p = packet(id)
    val rest = packets.filter(q => q.id != id)
    val response = { id: nextID, tx: p.tx, rcode: if (p.tx == 1) 2 else 5 }
    all {
      packets' = if (p.rcode == 0) rest.union(Set(response)) else rest,
      nextID' = if (p.rcode == 0) nextID + 1 else nextID,
      failed' = if (p.rcode == 2) failed + 1 else failed,
      refused' = if (p.rcode == 5) refused + 1 else refused,
    }
  }

  action step = any { deliver, query, any { duplicate, drop } }

  val safe = and {
    packets.size() <= 4, ids.size() == packets.size(),
    packets.forall(p => p.id > 0 and p.id < nextID),
    packets.forall(p =>
      (p.tx == 1 and (p.rcode == 0 or p.rcode == 2)) or
      (p.tx == 2 and (p.rcode == 0 or p.rcode == 5))),
    failed >= 0, refused >= 0,
    failed + refused + packets.size() <= nextID - 1,
  }

  observation gotServfail = failed > 0
  observation gotRefused = refused > 0
}
