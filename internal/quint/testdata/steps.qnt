// Ways to name a step and to pick inputs.
module steps {
  type Job = { id: int, owner: str }
  type Mode = Idle | Busy(int)
  var x: int
  var jobs: Set[Job]
  var mode: Mode
  var seen: str -> int

  action keep = all { jobs' = jobs, mode' = mode, seen' = seen }
  action init = all { x' = 0, jobs' = Set(), mode' = Idle, seen' = Map() }

  action inc = all { x' = x + 1, keep }
  action dec = all { x > 0, x' = x - 1, keep }
  action group = any { inc, dec }
  action wrapped = all { x < 100, reset }
  action reset = all { x' = 0, keep }
  action add(k) = {
    nondet more = 1.to(2).powerset().oneOf()
    all { x' = x + k + more.size(), keep }
  }
  action choice = if (x > 5) reset else inc
  action enqueue(j) = all {
    jobs' = jobs.union(Set(j)), x' = x, mode' = Busy(j.id), seen' = seen.put(j.owner, j.id)
  }

  action step = any {
    group,
    wrapped,
    { nondet by = 1.to(3).oneOf() add(by) },
    choice,
    { nondet job = tuples(1.to(2), Set("a", "b")).map(((i, o)) => { id: i, owner: o }).oneOf() enqueue(job) },
  }

  val safe = x >= 0
  observation filled = jobs.size() == 4

  action silent = any { inc, all { x' = 7, jobs' = jobs, mode' = mode, seen' = seen } }
  action mixed = any { inc, { nondet k = 1.to(2).oneOf() all { k > 0, inc } } }
}
