// The monitor observes the protocol. The protocol never reads its deadline.
module server {
  import response as rsp from "./response"

  var window: rsp::Window
  var submitted: bool
  var up: bool
  var recovered: bool
  var deferred: bool
  var served: int

  action init = all {
    window' = rsp::idle(2), submitted' = false, up' = true,
    recovered' = false, deferred' = false, served' = 0,
  }

  val waiting = submitted and served == 0
  action submit = all {
    not(submitted), submitted' = true, window' = rsp::trigger(window),
    up' = up, recovered' = recovered, deferred' = deferred, served' = served,
  }
  action outage = all {
    waiting, up, up' = false, recovered' = recovered,
    window' = rsp::advance(window, false, false),
    submitted' = submitted, deferred' = deferred, served' = served,
  }
  action recover = all {
    not(up), up' = true, recovered' = true,
    window' = rsp::advance(window, false, false),
    submitted' = submitted, deferred' = deferred, served' = served,
  }
  action decide(answer) = all {
    waiting, up, deferred' = not(answer),
    served' = if (answer) served + 1 else served,
    window' = rsp::advance(window, true, answer),
    submitted' = submitted, up' = up, recovered' = recovered,
  }
  action idle = all {
    served == 1, served' = served, window' = window, submitted' = submitted,
    up' = up, recovered' = recovered, deferred' = deferred,
  }
  val atMostOnce = served <= 1
  val timely = rsp::safe(window)
  observation triggered = waiting and window.pending
  observation recoveredPending = recovered and waiting and up and window.remaining == 1
  observation completedAfterRecovery = recovered and served == 1 and not(window.pending)
}

module service {
  import server.*
  action step = any {
    submit, outage, recover, decide(true), all { not(deferred), decide(false) }, idle,
  }
}

// Removing only the deferral guard permits an infinite stream of deferrals.
module starved {
  import server.*
  action step = any { submit, outage, recover, decide(true), decide(false), idle }
}
