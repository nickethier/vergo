// One logical transfer. false carries the command, true its acknowledgment.
// The bound is on in-flight packets. Retired transmission ids are never reused.
module outbox {
  import network as net from "../../../../specs/network"
  pure val nodes = Set("c", "w")
  var messages: Set[net::Packet[bool]]
  var nextID: int
  var down: Set[str]
  var split: bool
  var phase: str
  var applied: bool
  var poolA: int
  var poolB: int
  // Ghost state for coverage and bounded progress.
  var recovered: bool
  var replayed: bool
  var deliveries: int

  action init = all {
    messages' = Set(), nextID' = 1, down' = Set(), split' = false,
    phase' = "new", applied' = false, poolA' = 3, poolB' = 0,
    recovered' = false, replayed' = false, deliveries' = 0,
  }

  action keepLedger = all {
    applied' = applied, poolA' = poolA, poolB' = poolB, replayed' = replayed,
  }
  action keepNetwork = all { messages' = messages, nextID' = nextID }
  action keepNodes = all { down' = down, split' = split, recovered' = recovered }
  action keepData = all { keepLedger, phase' = phase, deliveries' = deliveries }
  action send = all {
    not(down.contains("c")), messages.size() < 3,
    messages' = messages.union(Set({id: nextID, body: false})),
    nextID' = nextID + 1, phase' = "pending", keepLedger, keepNodes, deliveries' = deliveries,
  }
  action submit = all { phase == "new", send }
  action retry = all { phase == "pending", send }

  val readyPackets = messages.filter(p => not(down.contains(if (p.body) "c" else "w")))
  action deliver = {
    nondet id = net::ids(readyPackets).oneOf()
    val rest = net::remove(messages, id)
    val ack = messages.contains({id: id, body: true})
    all {
      not(split), keepNodes,
      deliveries' = deliveries + 1,
      if (ack) all {
        messages' = rest, nextID' = nextID, phase' = "done", keepLedger,
      } else all {
        messages' = rest.union(Set({id: nextID, body: true})), nextID' = nextID + 1,
        phase' = phase, applied' = true, replayed' = (replayed or applied),
        poolA' = if (applied) poolA else poolA - 1,
        poolB' = if (applied) poolB else poolB + 1,
      },
    }
  }
  action drop = {
    nondet id = net::ids(messages).oneOf()
    all { messages' = net::remove(messages, id), nextID' = nextID, keepNodes, keepLedger,
          phase' = phase, deliveries' = 0 }
  }
  action duplicate = {
    nondet id = net::ids(messages).oneOf()
    all { messages.size() < 3, messages' = net::duplicate(messages, id, nextID),
          nextID' = nextID + 1, keepNodes, keepLedger, phase' = phase, deliveries' = 0 }
  }
  action partition = all {
    not(split), split' = true, down' = down, recovered' = recovered, keepNetwork, keepData,
  }
  action heal = all {
    split, split' = false, down' = down, recovered' = recovered, keepNetwork, keepData,
  }
  action crash = {
    nondet node = nodes.exclude(down).oneOf()
    all { down' = down.union(Set(node)), split' = split, recovered' = recovered, keepNetwork, keepData }
  }
  action restart = {
    nondet node = down.oneOf()
    all { down' = down.exclude(Set(node)), split' = split, recovered' = true, keepNetwork, keepData }
  }

  action step = any { submit, retry, deliver, drop, duplicate, partition, heal, crash, restart }

  // With no further loss or duplication, at most three requests can be
  // delivered before only acks remain. Progress requires continued delivery.
  val safe = and {
    poolA + poolB == 3, poolB == (if (applied) 1 else 0),
    phase != "done" or applied, messages.forall(p => not(p.body) or applied),
    net::unique(messages), messages.size() <= 3,
    deliveries < 4 or phase == "done",
  }
  observation completed = phase == "done"
  observation recoveredCommit = recovered and phase == "done"
  observation duplicateAppliedOnce = replayed and poolB == 1
  observation isolatedPending = split and phase == "pending"
  observation deliveredFour = deliveries >= 4
}
