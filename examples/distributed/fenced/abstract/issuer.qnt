// One serialized issuer, one resource, one slot for a delayed write.
// Successful grant replies arrive immediately. Tokens name grant epochs.
// Each epoch lasts two elapsed ticks. There is no renewal in this model.
module issuer {
  import fencing as lease from "../../../../specs/fencing"

  pure val ttl = 2
  var now: int
  var epoch: int
  var until: int
  var pending: int
  var high: int

  // Observe grant spacing and the largest token presented independently
  // of issuer eligibility and resource acceptance.
  var protectedUntil: int
  var highWater: int
  var badDecision: bool
  var rejected: bool

  action init = all {
    now' = 0, epoch' = 0, until' = 0, pending' = 0, high' = 0,
    protectedUntil' = 0, highWater' = 0, badDecision' = false, rejected' = false,
  }

  action keepIssuer = all { epoch' = epoch, until' = until, protectedUntil' = protectedUntil }
  action keepResource = all { high' = high, highWater' = highWater, rejected' = rejected }

  action tick = all {
    keepIssuer, keepResource, pending' = pending, badDecision' = badDecision,
    now' = now + 1,
  }
  action grant = all {
    now >= until, now' = now, pending' = pending, keepResource,
    epoch' = epoch + 1, until' = now + ttl,
    protectedUntil' = now + ttl, badDecision' = (badDecision or now < protectedUntil),
  }
  action delay = all {
    epoch > 0, now < until, pending == 0,
    keepIssuer, keepResource, now' = now, badDecision' = badDecision,
    pending' = epoch,
  }

  // A newer write may overtake the delayed one. Expiry alone does not
  // fence a writer. The resource knows only the tokens it has seen.
  action write(token: int, remaining: int): bool = {
    val accepted = lease::accepts(high, token)
    all {
      keepIssuer, now' = now, pending' = remaining,
      high' = if (accepted) token else high,
      highWater' = if (token > highWater) token else highWater,
      badDecision' = (badDecision or (accepted != (token >= highWater))),
      rejected' = (rejected or (not(accepted) and token < highWater)),
    }
  }
  action immediate = all { epoch > 0, now < until, write(epoch, pending) }
  action deliver = all { pending > 0, write(pending, 0) }
  action step = any { grant, tick, delay, immediate, deliver }

  val safe = and {
    not(badDecision), until == protectedUntil, high == highWater,
    high <= epoch, pending <= epoch,
  }

  observation twoGrants = epoch >= 2
  observation staleRejected = rejected

  // Historical controls for research/fenced33c/measure.py only.
  // The receipt checks the observations directly with --observation.
  val noTwoGrants = not(twoGrants)
  val noStaleRejection = not(staleRejected)
}
