// Small executable checks for the helpers. In particular, the same body
// can be in flight twice, and an earlier transmission may arrive last.
module kit {
  import network as net from "./network"
  import stream as tcp from "./stream"
  import recovery as disk from "./recovery"
  import fencing as lease from "./fencing"
  import response as rsp from "./response"

  pure val original = Set({ id: 1, body: "write" })
  var packets: Set[net::Packet[str]]
  var copied: bool
  action init = all { packets' = original, copied' = false }

  action duplicate = all {
    not(copied),
    copied' = true,
    net::canDuplicate(packets, 1, 2),
    packets' = net::duplicate(packets, 1, 2),
  }
  action consume = all {
    packets.size() > 0,
    copied' = copied,
    nondet mid = net::ids(packets).oneOf()
    packets' = net::remove(packets, mid),
  }
  action drained = all { packets == Set(), packets' = packets, copied' = copied }
  action step = any { duplicate, consume, drained }
  val reordered = copied and packets == original

  pure val networkChecks = {
    val blocked = net::partition(Set(), "a", "b")
    val copies = net::duplicate(original, 1, 2)
    and {
      not(net::reachable(blocked, "b", "a")),
      net::reachable(blocked, "b", "c"),
      net::heal(blocked, "b", "a") == Set(),
      copies.size() == 2,
      net::remove(copies, 2) == original,
      not(net::canDuplicate(original, 1, 1)),
      not(net::canDuplicate(original, 3, 2)),
    }
  }

  pure val streamChecks = {
    val asked = tcp::request(tcp::request(tcp::dial, 1), 2)
    val answered = tcp::answer(tcp::requestArrives(asked), 1)
    val left = tcp::giveUp(answered)
    and {
      asked.toServer == [1, 2],
      answered == { open: true, toServer: [2], toClient: [1] },
      tcp::answerArrives(answered).toClient == [],
      left == { open: false, toServer: [2], toClient: [] },
      tcp::answer(tcp::requestArrives(left), 2) == tcp::break(asked),
      tcp::request(left, 3) == left,
    }
  }

  pure val recoveryChecks = {
    val dirty = disk::write(disk::boot(1), 2)
    val down = disk::crash(dirty)
    and {
      dirty.volatile == 2,
      dirty.durable == 1,
      not(down.up),
      disk::write(down, 3) == down,
      disk::restart(down) == disk::boot(1),
      disk::restart(disk::crash(disk::sync(dirty))) == disk::boot(2),
    }
  }

  pure val leaseChecks = {
    val first = lease::grant(lease::vacant, "a", 0, 2)
    val second = lease::grant(first, "b", 2, 3)
    val highest = lease::fence(0, second.epoch)
    and {
      lease::holds(first, "a", 1, 1),
      lease::grant(first, "b", 1, 3) == first,
      not(lease::holds(first, "a", 1, 2)),
      lease::holds(second, "b", 2, 2),
      not(lease::accepts(highest, first.epoch)),
      lease::fence(highest, first.epoch) == 2,
    }
  }

  pure val responseChecks = {
    val openWindow = rsp::trigger(rsp::idle(2))
    val lastChance = rsp::advance(openWindow, true, false)
    val late = rsp::advance(lastChance, true, false)
    and {
      not(rsp::safe(rsp::idle(0))),
      rsp::safe(lastChance),
      rsp::trigger(lastChance) == lastChance,
      rsp::advance(lastChance, false, false) == lastChance,
      rsp::advance(lastChance, true, true) == rsp::idle(2),
      not(rsp::safe(late)),
      not(rsp::safe(rsp::advance(late, true, true))),
    }
  }

  val safe = net::unique(packets) and packets.forall(p => p.body == "write")
    and networkChecks and streamChecks and recoveryChecks and leaseChecks and responseChecks
}
