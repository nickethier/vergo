// A fair scheduler keeps taking non-stuttering steps while work remains.
// It may choose any enabled action. Neither spec assumes that serve itself is fair.
module scheduler {
  var done: bool
  var turn: bool
  action init = all { done' = false, turn' = false }
  action serve = all { not(done), done' = true, turn' = turn }
  action pass = all { not(done), done' = false, turn' = not(turn) }
  action idle = all { done, done' = done, turn' = turn }
  action step = any { serve, idle, all { not(turn), pass } }
  action mutant = any { serve, idle, pass }
  temporal healthy = weakFair(step, (done, turn)) implies eventually(done)
  temporal faulty = weakFair(mutant, (done, turn)) implies eventually(done)
}
