// At most one outstanding request. Only polls count toward the deadline.
module deadline {
  var pending: bool
  var polls: int

  action init = all { pending' = false, polls' = 0 }
  action submit = all { not(pending), pending' = true, polls' = 0 }
  action poll = {
    nondet busy = Set(true, false).oneOf()
    all {
      pending,
      polls' = polls + 1,
      pending' = (busy and polls == 0),
    }
  }
  action step = any { submit, poll }

  val timely = polls <= 2 and (polls < 2 or not(pending))
  observation triggered = pending and polls == 0
  observation deferred = pending and polls == 1
  observation completedAtLimit = not(pending) and polls == 2
}
