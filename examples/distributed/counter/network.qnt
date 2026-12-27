// Copied from Vergo with vergo model add network. You can change it.
// A packet id identifies a transmission, not a logical request. Include the
// request id and endpoints in body when the protocol needs them.
module network {
  type Packet[a] = { id: int, body: a }

  pure def ids(q: Set[Packet[a]]): Set[int] = q.map(p => p.id)
  pure def unique(q: Set[Packet[a]]): bool = ids(q).size() == q.size()

  // Drop and deliver both consume one packet. Choosing among enabled ids
  // models arbitrary reordering. The caller guards that mid is present.
  pure def remove(q: Set[Packet[a]], mid: int): Set[Packet[a]] =
    q.filter(p => p.id != mid)

  pure def canDuplicate(q: Set[Packet[a]], mid: int, fresh: int): bool =
    ids(q).contains(mid) and not(ids(q).contains(fresh))

  // Supply a monotonically increasing fresh id so retired packets cannot
  // be confused with new ones. A disabled duplicate leaves q unchanged.
  pure def duplicate(q: Set[Packet[a]], mid: int, fresh: int): Set[Packet[a]] =
    if (canDuplicate(q, mid, fresh))
      q.union(q.filter(p => p.id == mid).map(p => { id: fresh, body: p.body }))
    else q

  // Symmetric partitions leave in-flight packets pending until drop or heal.
  type Links = Set[(str, str)]
  pure def partition(blocked: Links, src: str, dst: str): Links =
    blocked.union(Set((src, dst), (dst, src)))
  pure def heal(blocked: Links, src: str, dst: str): Links =
    blocked.exclude(Set((src, dst), (dst, src)))
  pure def reachable(blocked: Links, src: str, dst: str): bool =
    not(blocked.contains((src, dst)))
}
