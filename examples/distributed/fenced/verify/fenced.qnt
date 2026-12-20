// A single serialized issuer atomically syncs its lease before publication.
// Its monotonic elapsed clock survives process restart. Only the issuer
// consults expiration. The resource checks the token on each write.
module fenced {
  import network as net from "../../../../specs/network"
  import fencing as lease from "../../../../specs/fencing"

  type Wire = { src: str, to: str, kind: str, token: int }
  pure val clients = Set("a", "b")
  pure val ttl = 2
  pure def larger(x: int, y: int): int = if (x > y) x else y

  var now: int
  var wall: int
  var down: bool
  var split: bool
  var epoch: int
  var owner: str
  var until: int
  var renewed: int
  var a: int
  var b: int
  var packets: Set[net::Packet[Wire]]
  var nextID: int
  var high: int
  var writes: int
  var rejected: int

  // History for safety and coverage. highWater counts every token presented
  // to the resource, independently of its decision to accept or reject.
  // The observer survives crashes. It times grants using elapsed ticks and
  // recognizes the first valid renewal independently of the issuer's guard.
  var protectedUntil: int
  var lastExtension: int
  var badDecision: bool
  var highWater: int
  var equalAcceptedSeen: bool
  var staleRejectedSeen: bool
  var expiredWrites: int
  var recoveredGrantSeen: bool
  var duplicateRenewalSeen: bool

  action init = all {
    protectedUntil' = 0, lastExtension' = 0, badDecision' = false,
    now' = 0, wall' = 0, down' = false, split' = false,
    epoch' = 0, owner' = "", until' = 0, renewed' = 0,
    a' = 0, b' = 0, packets' = Set(), nextID' = 1,
    high' = 0, writes' = 0, rejected' = 0, highWater' = 0, expiredWrites' = 0,
    equalAcceptedSeen' = false, staleRejectedSeen' = false,
    recoveredGrantSeen' = false, duplicateRenewalSeen' = false,
  }

  action keepIssuer = all {
    protectedUntil' = protectedUntil, lastExtension' = lastExtension, badDecision' = badDecision,
    epoch' = epoch, owner' = owner, until' = until, renewed' = renewed,
    duplicateRenewalSeen' = duplicateRenewalSeen,
  }
  action keepResource = all {
    high' = high, writes' = writes, rejected' = rejected,
    equalAcceptedSeen' = equalAcceptedSeen, staleRejectedSeen' = staleRejectedSeen,
    expiredWrites' = expiredWrites, highWater' = highWater,
  }
  action keepClients = all { a' = a, b' = b }
  action keepNetwork = all { packets' = packets, nextID' = nextID }
  action keepService = all { keepIssuer, keepResource, keepClients }
  action keepTimes = all { now' = now, wall' = wall }
  action keepProcess = all { down' = down, recoveredGrantSeen' = recoveredGrantSeen }
  action keepWorld = all { keepProcess, keepTimes, split' = split }
  action tick = all {
    keepProcess, keepNetwork, keepService, split' = split,
    now' = now + 1, wall' = wall + 1,
  }
  action jump = all {
    keepProcess, keepNetwork, keepService, split' = split,
    now' = now, wall' = wall + 3,
  }
  action crash = all {
    not(down), down' = true, split' = split, recoveredGrantSeen' = recoveredGrantSeen,
    keepTimes, keepNetwork, keepService,
  }
  action restart = all {
    down, down' = false, split' = split, recoveredGrantSeen' = (recoveredGrantSeen or epoch > 0),
    keepTimes, keepNetwork, keepService,
  }
  action partition = all {
    not(split), split' = true, keepProcess, keepTimes, keepNetwork, keepService,
  }
  action heal = all {
    split, split' = false, keepProcess, keepTimes, keepNetwork, keepService,
  }

  def known(who: str): int = if (who == "a") a else b
  val holders = clients.filter(c => known(c) > 0)
  action send(body: Wire): bool = all {
    packets.size() < 4, keepWorld, keepService,
    packets' = packets.union(Set({ id: nextID, body: body })), nextID' = nextID + 1,
  }
  action acquire = {
    nondet who = clients.oneOf()
    send({ src: who, to: "issuer", kind: "get", token: 0 })
  }
  action renew = {
    nondet who = holders.oneOf()
    send({ src: who, to: "issuer", kind: "renew", token: known(who) })
  }
  action write = {
    nondet who = holders.oneOf()
    send({ src: who, to: "resource", kind: "write", token: known(who) })
  }
  action drop = {
    nondet id = net::ids(packets).oneOf()
    all {
      keepWorld, keepService, nextID' = nextID, packets' = net::remove(packets, id),
    }
  }
  action duplicate = {
    nondet id = net::ids(packets).oneOf()
    all {
      packets.size() < 4, keepWorld, keepService,
      nextID' = nextID + 1, packets' = net::duplicate(packets, id, nextID),
    }
  }

  val current = { owner: owner, epoch: epoch, until: until }
  val ready = packets.filter(p => not(
    (down and p.body.to == "issuer") or
    (split and p.body.src == "a" and p.body.to == "resource")
  ))
  action deliver = {
    nondet id = net::ids(ready).oneOf()
    val msg = ready.map(p => (p.id, p.body)).setToMap().get(id)
    val rest = net::remove(packets, id)
    val granting = msg.kind == "get" and lease::canGrant(current, msg.src, now, ttl)
    val extending = msg.kind == "renew" and lease::holds(current, msg.src, msg.token, now)
    val writing = msg.kind == "write"
    val accepted = writing and lease::accepts(high, msg.token)
    val firstRenewal = and {
      msg.kind == "renew", msg.src == owner, msg.token == epoch,
      lastExtension < epoch, now < protectedUntil,
    }
    val reply = { src: "issuer", to: msg.src, kind: "grant", token: epoch + 1 }
    all {
      keepWorld,
      packets' = if (granting) rest.union(Set({ id: nextID, body: reply })) else rest,
      nextID' = if (granting) nextID + 1 else nextID,
      protectedUntil' = if (granting) now + ttl else if (firstRenewal) protectedUntil + ttl else protectedUntil,
      lastExtension' = if (firstRenewal) epoch else lastExtension,
      badDecision' = or {
        badDecision,
        granting and now < protectedUntil,
        // Compare both outcomes to the pre-write watermark. The resource
        // allows repeated operations even after expiry until a higher fence.
        writing and (accepted != (msg.token > 0 and msg.token >= highWater)),
      },
      owner' = if (granting) msg.src else owner,
      epoch' = if (granting) epoch + 1 else epoch,
      until' = if (granting) now + ttl else if (extending and renewed != epoch) until + ttl else until,
      renewed' = if (extending) epoch else renewed,
      duplicateRenewalSeen' = (duplicateRenewalSeen or (extending and renewed == epoch)),
      a' = if (msg.kind == "grant" and msg.to == "a") larger(a, msg.token) else a,
      b' = if (msg.kind == "grant" and msg.to == "b") larger(b, msg.token) else b,
      high' = if (accepted) msg.token else high,
      highWater' = if (writing) larger(highWater, msg.token) else highWater,
      equalAcceptedSeen' = (equalAcceptedSeen or (accepted and msg.token > 0 and msg.token == highWater)),
      staleRejectedSeen' = (staleRejectedSeen or
        (writing and not(accepted) and msg.token > 0 and msg.token < highWater)),
      writes' = if (accepted) writes + 1 else writes,
      rejected' = if (writing and not(accepted)) rejected + 1 else rejected,
      expiredWrites' = if (accepted and (msg.token < epoch or now >= until)) expiredWrites + 1 else expiredWrites,
    }
  }

  // Schedule packet handling separately from fault injection so that a
  // large number of fault actions does not overwhelm normal execution.
  action step = any {
    deliver, tick, any { acquire, renew, write },
    any { jump, crash, restart, partition, heal, drop, duplicate },
  }

  val safe = and {
    not(badDecision), until == protectedUntil, renewed == lastExtension,
    high == highWater, high <= epoch, a <= epoch, b <= epoch,
    renewed <= epoch, until <= now + 2 * ttl,
    expiredWrites <= writes, packets.size() <= 4, net::unique(packets),
    packets.forall(p => p.id < nextID and p.body.token <= epoch),
  }
  observation granted = a > 0 or b > 0
  observation renewedOnce = renewed > 0
  observation recoveredGrant = recoveredGrantSeen
  observation equalAccepted = equalAcceptedSeen
  observation staleRejected = staleRejectedSeen
  observation expiredAccepted = expiredWrites > 0
  observation isolatedWrite = split and packets.exists(p => p.body.src == "a" and p.body.kind == "write")
  observation duplicateRenewal = duplicateRenewalSeen
}
