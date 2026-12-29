// A focused resource history with grants 1 and 2 already issued. Delay a
// duplicate of A's write across a crash after B has advanced the fence.
module recovery {
  import fencing as lease from "../../../../specs/fencing"

  var pending: Set[{ id: int, token: int }]
  var nextID: int
  var down: bool
  var restarted: bool
  // Observe completed decisions and the fence at the last completion.
  var decisions: List[bool]
  var high: int

  action init = all {
    pending' = Set(), nextID' = 1, down' = false, restarted' = false,
    decisions' = [], high' = 0,
  }
  action keepProcess = all { down' = down, restarted' = restarted }
  action keepHistory = all { decisions' = decisions, high' = high }
  action keepWire = all { pending' = pending, nextID' = nextID }

  action write = {
    nondet who = (if (nextID == 1) Set("a") else Set("b")).oneOf()
    all {
      nextID == 1 or (nextID == 3 and high == 1),
      pending' = pending.union(Set({ id: nextID, token: if (who == "a") 1 else 2 })),
      nextID' = nextID + 1, keepHistory, keepProcess,
    }
  }
  action duplicate = {
    nondet id = Set(1).oneOf()
    all {
      nextID == 2, pending.exists(p => p.id == id),
      pending' = pending.union(Set({ id: nextID, token: 1 })),
      nextID' = nextID + 1, keepHistory, keepProcess,
    }
  }
  action deliver = {
    nondet id = pending.filter(p => or {
      p.id == 1 and nextID == 3, p.id == 3, p.id == 2 and restarted,
    }).map(p => p.id).oneOf()
    val token = pending.map(p => (p.id, p.token)).setToMap().get(id)
    all {
      not(down), pending' = pending.filter(p => p.id != id), nextID' = nextID,
      decisions' = decisions.append(lease::accepts(high, token)),
      high' = lease::fence(high, token), keepProcess,
    }
  }
  action crashResource = all {
    high == 2, not(down), not(restarted), down' = true, restarted' = false,
    keepWire, keepHistory,
  }
  action restartResource = all {
    down, down' = false, restarted' = true, keepWire, keepHistory,
  }
  action step = any { write, duplicate, deliver, crashResource, restartResource }

  val safe = and {
    restarted implies (high == 2 and not(down)),
    (restarted and pending == Set()) implies decisions == [true, true, false],
  }
  observation staleAfterRestart = restarted and pending == Set() and decisions == [true, true, false]
}
