// Linearizability search over real-time interval-stamped operations.
//
// A protocol module supplies State, Event, initial and
// transition(s, ev): Set[State]. A configuration pairs a protocol state with
// the ids of the operations already linearized. One call to advance linearizes
// exactly one more operation in every configuration: any pending operation that
// no other pending operation precedes may go next, and each state returned by
// transition yields a successor. Equal (state, done) pairs collapse because
// configurations live in a set. An empty set means no linearization exists.
//
// o is preceded by p when p returned before o was invoked. Events recorded by
// one call share its interval and keep their recorded (id) order.
module vergo_trace_engine {
  type Op[e] = { id: int, invoke: int, ret: int, ev: e }
  type Config[s] = { st: s, done: Set[int] }

  pure def precedes(p: Op[e], o: Op[e]): bool =
    p.ret < o.invoke or (p.invoke == o.invoke and p.id < o.id)

  pure def nextOps(ops: Set[Op[e]], done: Set[int]): Set[Op[e]] = {
    val pending = ops.filter(o => not(done.contains(o.id)))
    pending.filter(o => pending.forall(p => not(precedes(p, o))))
  }

  pure def advance(configs: Set[Config[s]], ops: Set[Op[e]], transition: (s, e) => Set[s]): Set[Config[s]] =
    configs.map(c =>
      nextOps(ops, c.done).map(o =>
        transition(c.st, o.ev).map(s2 => { st: s2, done: c.done.union(Set(o.id)) })
      ).flatten()
    ).flatten()

  pure def collapse(configs: Set[Config[s]]): Set[Config[s]] =
    configs.map(c => { st: c.st, done: Set() })
}
