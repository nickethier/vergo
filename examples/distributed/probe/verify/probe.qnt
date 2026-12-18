// A client sends probe 1 at startup. Server time is independent of client
// elapsed time. Only an explicit fire expires the current read deadline.
module probe {
  import network as net from "../../../../specs/network"
  type Wire = { seq: int, reply: bool, stamp: int }
  type Flight = Set[net::Packet[Wire]]
  pure def request(id: int, seq: int): net::Packet[Wire] =
    { id: id, body: { seq: seq, reply: false, stamp: 0 } }

  var packets: Flight
  var nextID: int
  var seq: int
  var replies: int
  var timeouts: int
  var ignored: int
  var lastStamp: int
  var elapsed: int
  var due: int
  var wall: int
  var paused: bool
  var up: bool
  var split: bool

  action init = all {
    packets' = Set(request(1,1)), nextID' = 2, seq' = 1,
    replies' = 0, timeouts' = 0, ignored' = 0, lastStamp' = 0,
    elapsed' = 0, due' = 2, wall' = 0, paused' = false, up' = true, split' = false,
  }
  action keepClient = all {
    seq' = seq, due' = due, replies' = replies, timeouts' = timeouts,
    ignored' = ignored, lastStamp' = lastStamp,
  }
  action keepClocks = all { elapsed' = elapsed, paused' = paused, wall' = wall }
  action keepPackets = all { packets' = packets, nextID' = nextID }
  action keepLinks = all { split' = split, up' = up }
  action tick = all {
    keepClient, keepPackets, keepLinks, paused' = paused,
    elapsed' = elapsed + (if (paused) 0 else 2), wall' = wall + (if (up) 1 else 0),
  }
  action toggle = all {
    keepClient, keepPackets, keepLinks, paused' = not(paused), wall' = wall, elapsed' = elapsed,
  }
  action jump = {
    nondet delta = Set(-3, 3).oneOf()
    all { up, keepClient, keepPackets, keepLinks, wall' = wall + delta, paused' = paused, elapsed' = elapsed }
  }
  action crash = all { up, up' = false, split' = split, keepClient, keepPackets, keepClocks }
  action restart = all {
    not(up), up' = true, split' = split, keepClient, keepPackets,
    wall' = 0, elapsed' = elapsed, paused' = paused,
  }
  action partition = all { not(split), split' = true, up' = up, keepClient, keepPackets, keepClocks }
  action heal = all { split, split' = false, up' = up, keepClient, keepPackets, keepClocks }
  action drop = {
    nondet id = net::ids(packets).oneOf()
    all { packets' = net::remove(packets,id), nextID' = nextID, keepClient, keepClocks, keepLinks }
  }
  action duplicate = {
    nondet id = net::ids(packets).oneOf()
    all { packets.size() < 4, packets' = net::duplicate(packets,id,nextID),
      nextID' = nextID+1, keepClient, keepClocks, keepLinks }
  }
  action fire = all {
    elapsed >= due, packets.size() < 4, keepLinks, keepClocks,
    timeouts' = timeouts+1, replies' = replies, ignored' = ignored, lastStamp' = lastStamp,
    due' = elapsed+2, seq' = seq+1, nextID' = nextID+1,
    packets' = packets.union(Set(request(nextID,seq+1))),
  }
  val ready = packets.filter(p => up or p.body.reply)
  action deliver = {
    nondet id = net::ids(ready).oneOf()
    val rest = net::remove(packets,id)
    val body = ready.map(p => (p.id, p.body)).setToMap().get(id)
    all {
      not(split), keepClocks, keepLinks,
      if (not(body.reply)) all {
        keepClient, nextID' = nextID+1,
        packets' = rest.union(Set({ id: nextID, body: { seq: body.seq, reply: true, stamp: wall } })),
      } else if (body.seq == seq) all {
        replies' = replies+1, lastStamp' = body.stamp, ignored' = ignored, timeouts' = timeouts,
        due' = elapsed+2, seq' = seq+1, nextID' = nextID+1,
        packets' = rest.union(Set(request(nextID,seq+1))),
      } else all {
        ignored' = ignored+1, replies' = replies, lastStamp' = lastStamp, timeouts' = timeouts,
        due' = due, seq' = seq, nextID' = nextID, packets' = rest,
      }
    }
  }
  action step = any { tick, toggle, jump, fire, deliver, duplicate, drop, crash, restart, partition, heal }
  val safe = and {
    seq == replies + timeouts + 1, packets.size() <= 4, net::unique(packets),
    packets.forall(p => p.id < nextID and p.body.seq <= seq),
  }
  observation received = replies > 0
  observation retried = timeouts > 0
  observation late = ignored > 0
  observation tie = not(split) and elapsed == due and packets.size() < 4 and packets.exists(p => p.body.reply and p.body.seq == seq)
}
