// One grant and one write per client. Validate the observed operation at
// the resource against fences it has actually seen. Neither time passing
// nor a grant elsewhere establishes a new fence at the resource.
module monitor {
  type Lease = { who: str, token: int }
  type Event = Grant(Lease) | Restart | Learn(Lease) | Write(Lease) | Accept(Lease) | Reject(Lease)
  type State = {
    epoch: int, high: int, issued: Set[Lease], learned: Set[Lease],
    pending: Set[Lease], recovered: bool, ok: bool
  }

  pure val initial: State = {
    epoch: 0, high: 0, issued: Set(), learned: Set(),
    pending: Set(), recovered: false, ok: true
  }

  pure def decide(s: State, l: Lease, accepted: bool): State = {
    ...s,
    pending: s.pending.exclude(Set(l)),
    high: if (accepted) l.token else s.high,
    ok: s.ok and s.pending.contains(l) and (accepted == (l.token >= s.high))
  }

  pure def update(s: State, ev: Event): State =
    match ev {
      | Grant(l) => {
          ...s, epoch: l.token, issued: s.issued.union(Set(l)),
          ok: s.ok and l.token == s.epoch + 1 and (s.recovered == (s.epoch == 1))
        }
      | Restart => { ...s, recovered: true, ok: s.ok and not(s.recovered) and s.epoch == 1 }
      | Learn(l) => { ...s, learned: s.learned.union(Set(l)), ok: s.ok and s.issued.contains(l) }
      | Write(l) => { ...s, pending: s.pending.union(Set(l)), ok: s.ok and s.learned.contains(l) }
      | Accept(l) => decide(s, l, true)
      | Reject(l) => decide(s, l, false)
    }

  pure def safe(s: State): bool = s.ok
}
