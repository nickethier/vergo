// Generic linearizability search used by every generated trace checker.
//
// A recorded trace is a list of operations. Each operation has an observed
// event and the ids of the operations that returned before it was invoked
// (its real-time predecessors). The trace is permitted by a spec iff the
// operations can be ordered so that (a) the order respects real-time
// precedence and (b) every event is an allowed transition of the spec.
//
// Instead of enumerating permutations we advance a set of configurations
// (spec state, ids already linearized) one operation at a time. Equal
// configurations collapse, so the search is memoized by construction.
module engine {
  type Op[e] = { id: int, preds: Set[int], ev: e }
  type Config[s] = { state: s, done: Set[int] }

  pure def ready(ops: List[Op[e]], done: Set[int]): List[Op[e]] =
    ops.select(o => not(done.contains(o.id)) and o.preds.subseteq(done))

  // All configurations reachable by linearizing exactly one more operation.
  pure def advance(cs: Set[Config[s]], ops: List[Op[e]], step: (s, e) => Set[s]): Set[Config[s]] =
    cs.map(c =>
      ops.ready(c.done).foldl(Set(), (acc, o) =>
        acc.union(step(c.state, o.ev).map(s2 => { state: s2, done: c.done.union(Set(o.id)) })))
    ).flatten()
}
