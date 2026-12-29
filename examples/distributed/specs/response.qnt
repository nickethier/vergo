// Copied from Vergo with vergo model add response. You can change it.
// One monitor per logical request. Count eligible decisions after the trigger.
// Nothing in this monitor guarantees that another eligible decision occurs.
module response {
  type Window = { limit: int, remaining: int, pending: bool }

  pure def idle(limit: int): Window =
    { limit: limit, remaining: limit, pending: false }

  pure def safe(w: Window): bool =
    w.remaining > 0 and w.remaining <= w.limit

  // Retries cannot extend an outstanding deadline.
  pure def trigger(w: Window): Window =
    { ...w, pending: true }

  // Answering on the final eligible decision is timely. Keep a missed
  // deadline visible even if an answer arrives later.
  pure def advance(w: Window, eligible: bool, answered: bool): Window =
    if (not(w.pending) or not(safe(w))) w
    else if (answered) idle(w.limit)
    else if (eligible) { ...w, remaining: w.remaining - 1 }
    else w
}
