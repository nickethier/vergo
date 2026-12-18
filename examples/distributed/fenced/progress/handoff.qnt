// Projection of contention.qnt onto the two scheduling variables.
// The response monitor there never enables or disables a transition.
module handoff {
  var owner: str
  var bypassed: bool
  action init = all { owner' = "", bypassed' = false }
  action grantA = all { owner == "", owner' = "a", bypassed' = true }
  action expire = all { owner == "a", owner' = "", bypassed' = bypassed }
  action grantB = all { owner == "", owner' = "b", bypassed' = bypassed }
  action idle = all { owner == "b", owner' = owner, bypassed' = bypassed }
  action step = any { all { not(bypassed), grantA }, expire, grantB, idle }
  action biased = any { grantA, expire, grantB, idle }

  temporal progress = weakFair(step, (owner, bypassed)) implies eventually(owner == "b")
  temporal starved = weakFair(biased, (owner, bypassed)) implies eventually(owner == "b")
}
