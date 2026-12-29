// Time is measured in grant decisions while B waits. Attach the
// monitor to each scheduler action without reading its deadline in guards.
module contention {
  import handoff as h from "./handoff"
  import response as rsp from "../../../../specs/response"
  var window: rsp::Window

  action init = all { h::init, window' = rsp::trigger(rsp::idle(2)) }
  action grantA = all { h::grantA, window' = rsp::advance(window, true, false) }
  action grantB = all { h::grantB, window' = rsp::advance(window, true, true) }
  action expire = all { h::expire, window' = window }
  action idle = all { h::idle, window' = window }
  val mayBypass = not(h::bypassed)

  val timely = rsp::safe(window)
  observation waiting = h::owner == "" and window.pending
  observation contended = h::owner == "a" and window.pending
  observation lastChance = h::owner == "" and window.pending and window.remaining == 1
  observation handedOff = h::bypassed and h::owner == "b" and not(window.pending)
}

module rotation {
  import contention.*
  action step = any { all { mayBypass, grantA }, expire, grantB, idle }
}

module biased {
  import contention.*
  action step = any { grantA, expire, grantB, idle }
}
