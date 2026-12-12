module workqueue {
  var phase: int
  var closed: bool
  var accepted: str -> bool
  var inFlight: str -> int
  var completed: str -> int
  var queued: int
  var result: str

  action init = all {
    phase' = 0, closed' = false, accepted' = Map(), inFlight' = Map(),
    completed' = Map(), queued' = 0, result' = "none",
  }
  // Hold the first job in its callback, leaving the second in the only buffer slot.
  action fill = all {
    phase' = 1, closed' = false, accepted' = Map("held" -> true, "queued" -> true),
    inFlight' = Map("held" -> 1), completed' = Map(), queued' = 1, result' = "accepted",
  }
  action drained = all { phase' = 2, closed' = true, inFlight' = Map(), queued' = 0 }
  action drainAccepted = all {
    drained, accepted' = accepted, completed' = Map("held" -> 1, "queued" -> 1),
  }
  action cancelSubmit = all { drainAccepted, result' = "canceled" }
  action closeDrain = all { drainAccepted, result' = "closed" }
  action concurrentRetry = all {
    drained, accepted' = accepted.put("retry", true),
    completed' = Map("held" -> 1, "queued" -> 1, "retry" -> 1), result' = "accepted+duplicate",
  }
  action cancelStep = any { all { phase == 0, fill }, all { phase == 1, cancelSubmit } }
  action drainStep = any { all { phase == 0, fill }, all { phase == 1, closeDrain } }
  action retryStep = any { all { phase == 0, fill }, all { phase == 1, concurrentRetry } }
}
