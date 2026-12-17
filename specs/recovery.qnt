// Single-node storage with one atomic sync boundary. Crash-stop models
// omit the restart action. Recovery models enable restart only while down.
module recovery {
  type Store[a] = { up: bool, durable: a, volatile: a }

  pure def boot(initial: a): Store[a] =
    { up: true, durable: initial, volatile: initial }
  pure def write(s: Store[a], v: a): Store[a] =
    if (s.up) { ...s, volatile: v } else s
  pure def sync(s: Store[a]): Store[a] =
    if (s.up) { ...s, durable: s.volatile } else s
  pure def crash(s: Store[a]): Store[a] =
    { up: false, durable: s.durable, volatile: s.durable }
  pure def restart(s: Store[a]): Store[a] =
    if (s.up) s else boot(s.durable)
}
