// One directed history. The issuer and resource sync independent records.
// Crashes preserve those records and do not erase completed decisions.
module joint {
  import fencing as lease from "../../../../specs/fencing"
  import network as net from "../../../../specs/network"

  type Wire = { src: str, to: str, kind: str, token: int }
  var cursor: int
  var now: int
  var down: bool
  var resourceDown: bool
  var a: int
  var b: int
  var packets: Set[net::Packet[Wire]]
  var nextID: int
  var issuer: { owner: str, epoch: int, until: int, renewed: int }
  var resource: { high: int, writes: int, rejected: int }
  var granted: List[bool]
  var decisions: List[bool]

  action init = all {
    cursor' = 0, now' = 0, down' = false, resourceDown' = false,
    a' = 0, b' = 0, packets' = Set(), nextID' = 1,
    issuer' = { owner: "", epoch: 0, until: 0, renewed: 0 },
    resource' = { high: 0, writes: 0, rejected: 0 },
    granted' = [], decisions' = [],
  }
  action keepProcess = all { down' = down, resourceDown' = resourceDown, now' = now }
  action keepService = all {
    a' = a, b' = b, issuer' = issuer, resource' = resource,
    granted' = granted, decisions' = decisions,
  }
  action keepWire = all { packets' = packets, nextID' = nextID }

  // Renew A's lease, duplicate its write and deliver only the original.
  action send(body: Wire): bool = all {
    keepProcess, keepService, nextID' = nextID + 1,
    packets' = packets.union(Set({ id: nextID, body: body })),
  }
  action acquire = {
    nondet who = (if (cursor == 0) Set("a") else Set("b")).oneOf()
    all {
      Set(0, 12, 16).contains(cursor),
      send({ kind: "get", src: who, to: "issuer", token: 0 }),
    }
  }
  action renew = {
    nondet who = Set("a").oneOf()
    all { cursor == 3, a > 0, send({ kind: "renew", src: who, to: "issuer", token: a }) }
  }
  action write = {
    nondet who = (if (cursor == 5) Set("a") else Set("b")).oneOf()
    val token = if (who == "a") a else b
    all {
      (cursor == 5 or cursor == 19), token > 0,
      send({ kind: "write", src: who, to: "resource", token: token }),
    }
  }
  action duplicate = {
    nondet id = Set(4).oneOf()
    all {
      cursor == 6, net::canDuplicate(packets, id, nextID),
      packets' = net::duplicate(packets, id, nextID), nextID' = nextID + 1,
      keepProcess, keepService,
    }
  }

  // Hold packet 5 over both restarts. B tries at the original deadline
  // (tick 2), then acquires at the renewed deadline (tick 4).
  action crash = all {
    cursor == 8, not(down), down' = true, resourceDown' = resourceDown,
    now' = now, keepWire, keepService,
  }
  action restart = all {
    cursor == 9, down, down' = false, resourceDown' = resourceDown,
    now' = now, keepWire, keepService,
  }
  action tick = all {
    Set(10, 11, 14, 15).contains(cursor), now' = now + 1,
    down' = down, resourceDown' = resourceDown, keepWire, keepService,
  }
  action crashResource = all {
    cursor == 21, not(resourceDown), resourceDown' = true, down' = down,
    now' = now, keepWire, keepService,
  }
  action restartResource = all {
    cursor == 22, resourceDown, resourceDown' = false, down' = down,
    now' = now, keepWire, keepService,
  }

  val deliveries = Map(1 -> 1, 2 -> 2, 4 -> 3, 7 -> 4, 13 -> 6, 17 -> 7, 18 -> 8, 20 -> 9, 23 -> 5)
  action deliver = {
    nondet id = net::ids(packets).filter(i => if (deliveries.keys().contains(cursor)) deliveries.get(cursor) == i else false).oneOf()
    val msg = packets.map(p => (p.id, p.body)).setToMap().get(id)
    val rest = net::remove(packets, id)
    val current = { owner: issuer.owner, epoch: issuer.epoch, until: issuer.until }
    val granting = msg.kind == "get" and lease::canGrant(current, msg.src, now, 2)
    val extending = msg.kind == "renew" and issuer.renewed != msg.token and
      lease::holds(current, msg.src, msg.token, now)
    val writing = msg.kind == "write"
    val accepted = lease::accepts(resource.high, msg.token)
    val reply = { kind: "grant", src: "issuer", to: msg.src, token: issuer.epoch + 1 }
    all {
      not(down), not(resourceDown), keepProcess,
      packets' = if (granting) rest.union(Set({ id: nextID, body: reply })) else rest,
      nextID' = if (granting) nextID + 1 else nextID,
      a' = if (msg.kind == "grant" and msg.to == "a") msg.token else a,
      b' = if (msg.kind == "grant" and msg.to == "b") msg.token else b,
      granted' = if (msg.kind == "get") granted.append(granting) else granted,
      decisions' = if (writing) decisions.append(accepted) else decisions,
      issuer' = if (granting) { owner: msg.src, epoch: issuer.epoch + 1, until: now + 2, renewed: issuer.renewed }
        else if (extending) { ...issuer, renewed: issuer.epoch, until: issuer.until + 2 } else issuer,
      resource' = if (not(writing)) resource
        else if (accepted) { ...resource, high: msg.token, writes: resource.writes + 1 }
        else { ...resource, rejected: resource.rejected + 1 },
    }
  }
  action step = all {
    cursor' = cursor + 1,
    any { acquire, renew, write, duplicate, deliver, crash, restart, tick, crashResource, restartResource },
  }

  val protected = now == 2 and granted == [true, false] and issuer.until == 4
  val complete = and {
    not(down), not(resourceDown), packets == Set(), granted == [true, false, true],
    decisions == [true, true, false], issuer.epoch == 2, resource.high == 2,
  }
  val safe = and {
    (cursor >= 5 and cursor < 18) implies (issuer.renewed == 1 and issuer.until == 4),
    cursor == 14 implies protected,
    cursor >= 21 implies resource.high == 2,
    cursor == 24 implies complete,
  }
  observation renewalProtected = cursor == 14 and protected
  observation staleAfterBothRestarts = cursor == 24 and complete
}
