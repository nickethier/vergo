// Three servers that run hashicorp/raft, as their clients and network see them.
//
// Covered: elections, votes, log replication, commits, and restarts that keep
// only what is on disk. Each message can be delayed, lost or answered late.
// Left out: timers, pre-vote, snapshots and membership changes.
module raft {
  type Entry = { term: int, cmd: int }

  // A request that one server sent, and the answer once the receiver gave it.
  // It is live while the sender still waits for that answer.
  type VoteCall = {
    from: int, to: int, term: int, lastIndex: int, lastTerm: int,
    live: bool, answered: bool, replyTerm: int, granted: bool
  }
  type AppendCall = {
    from: int, to: int, term: int, prev: int, prevTerm: int,
    entries: List[Entry], commit: int,
    live: bool, answered: bool, replyTerm: int, success: bool, lastLog: int
  }

  pure val SERVERS = Set(1, 2, 3)
  pure val NOBODY = 0
  // One entry for each request, so that a leader can be ahead by several.
  pure val BATCH = 1
  // What an entry holds: the first configuration, a new leader's empty entry,
  // or a client's command, numbered from 1.
  pure val CONFIG = -1
  pure val NOOP = 0
  // Few elections and restarts, so that most steps make progress.
  pure val MAX_TERM = 4
  pure val MAX_RESTARTS = 2

  // What the test reads back from each server.
  var role: int -> str
  var term: int -> int
  var votedTerm: int -> int
  var votedFor: int -> int
  var leader: int -> int
  var log: int -> List[Entry]
  var commit: int -> int
  var applied: int -> List[int]

  // What only the model knows.
  var votes: int -> Set[int]
  var nextIndex: int -> (int -> int)
  var matched: int -> (int -> int)
  var voteCalls: Set[VoteCall]
  var appendCalls: Set[AppendCall]
  var elected: Set[(int, int)]
  var commands: int
  var restarts: int

  pure def smaller(a: int, b: int): int = if (a < b) a else b
  pure def larger(a: int, b: int): int = if (a > b) a else b
  pure def termAt(entries: List[Entry], index: int): int =
    if (index < 1 or index > entries.length()) 0 else entries[index - 1].term
  pure def lastTermOf(entries: List[Entry]): int = termAt(entries, entries.length())
  pure def commandsIn(entries: List[Entry]): List[int] =
    entries.foldl([], (seen, e) => if (e.cmd > 0) seen.append(e.cmd) else seen)
  pure def upTo(entries: List[Entry], index: int): List[Entry] = entries.slice(0, index)
  pure def majority(who: Set[int]): bool = who.size() * 2 > SERVERS.size()

  action init = all {
    role' = SERVERS.mapBy(_ => "Follower"),
    term' = SERVERS.mapBy(_ => 1),
    votedTerm' = SERVERS.mapBy(_ => 0),
    votedFor' = SERVERS.mapBy(_ => NOBODY),
    leader' = SERVERS.mapBy(_ => NOBODY),
    log' = SERVERS.mapBy(_ => [{ term: 1, cmd: CONFIG }]),
    commit' = SERVERS.mapBy(_ => 0),
    applied' = SERVERS.mapBy(_ => []),
    votes' = SERVERS.mapBy(_ => Set()),
    nextIndex' = SERVERS.mapBy(_ => SERVERS.mapBy(_ => 1)),
    matched' = SERVERS.mapBy(_ => SERVERS.mapBy(_ => 0)),
    voteCalls' = Set(),
    appendCalls' = Set(),
    elected' = Set(),
    commands' = 0,
    restarts' = 0,
  }

  action keepLogs = all { log' = log, commit' = commit, applied' = applied }
  action keepVotes = all { votedTerm' = votedTerm, votedFor' = votedFor }
  action keepLeading = all { nextIndex' = nextIndex, matched' = matched, commands' = commands }

  // A server is told to stand for election at once, as in a leadership
  // transfer. This starts an election at a chosen moment, without a clock.
  action timeoutNow(n: int): bool = all {
    role.get(n) != "Candidate",
    term.get(n) < MAX_TERM,
    role' = role.set(n, "Candidate"),
    term' = term.set(n, term.get(n) + 1),
    votedTerm' = votedTerm.set(n, term.get(n) + 1),
    votedFor' = votedFor.set(n, n),
    leader' = leader.set(n, NOBODY),
    votes' = votes.set(n, Set(n)),
    voteCalls' = voteCalls.union(SERVERS.exclude(Set(n)).map(peer => {
      from: n, to: peer, term: term.get(n) + 1,
      lastIndex: log.get(n).length(), lastTerm: lastTermOf(log.get(n)),
      live: true, answered: false, replyTerm: 0, granted: false
    })),
    appendCalls' = appendCalls,
    elected' = elected,
    restarts' = restarts,
    keepLogs,
    keepLeading,
  }

  action receiveVote(call: VoteCall): bool = {
    val n = call.to
    val old = call.term < term.get(n)
    val newer = call.term > term.get(n)
    val myTerm = if (newer) call.term else term.get(n)
    val again = votedTerm.get(n) == call.term
    val upToDate = or {
      call.lastTerm > lastTermOf(log.get(n)),
      call.lastTerm == lastTermOf(log.get(n)) and call.lastIndex >= log.get(n).length(),
    }
    val granted = and {
      not(old),
      if (again) votedFor.get(n) == call.from else upToDate,
    }
    all {
      not(call.answered),
      role' = if (newer) role.set(n, "Follower") else role,
      term' = term.set(n, myTerm),
      leader' = if (newer) leader.set(n, NOBODY) else leader,
      votedTerm' = if (granted) votedTerm.set(n, call.term) else votedTerm,
      votedFor' = if (granted) votedFor.set(n, call.from) else votedFor,
      voteCalls' = voteCalls.exclude(Set(call)).union(
        if (call.live) Set({ ...call, answered: true, replyTerm: myTerm, granted: granted }) else Set()),
      votes' = votes,
      appendCalls' = appendCalls,
      elected' = elected,
      restarts' = restarts,
      keepLogs,
      keepLeading,
    }
  }

  action receiveVoteReply(call: VoteCall): bool = {
    val n = call.from
    val waiting = role.get(n) == "Candidate" and term.get(n) == call.term
    val behind = waiting and call.replyTerm > call.term
    val mine = if (waiting and not(behind) and call.granted) votes.get(n).union(Set(call.to)) else votes.get(n)
    val wins = waiting and not(behind) and majority(mine)
    val longer = log.get(n).append({ term: term.get(n), cmd: NOOP })
    all {
      call.answered,
      voteCalls' = voteCalls.exclude(Set(call)),
      role' = if (wins) role.set(n, "Leader") else if (behind) role.set(n, "Follower") else role,
      term' = if (behind) term.set(n, call.replyTerm) else term,
      leader' = if (wins) leader.set(n, n) else if (behind) leader.set(n, NOBODY) else leader,
      votes' = votes.set(n, mine),
      log' = if (wins) log.set(n, longer) else log,
      nextIndex' = if (wins) nextIndex.set(n, SERVERS.mapBy(_ => longer.length())) else nextIndex,
      matched' = if (wins) matched.set(n, SERVERS.mapBy(p => if (p == n) longer.length() else 0)) else matched,
      elected' = if (wins) elected.union(Set((term.get(n), n))) else elected,
      restarts' = restarts,
      commit' = commit,
      applied' = applied,
      appendCalls' = appendCalls,
      commands' = commands,
      keepVotes,
    }
  }

  // A client gives the leader a command.
  action propose(n: int): bool = all {
    role.get(n) == "Leader",
    commands' = commands + 1,
    log' = log.set(n, log.get(n).append({ term: term.get(n), cmd: commands + 1 })),
    matched' = matched.set(n, matched.get(n).set(n, log.get(n).length() + 1)),
    nextIndex' = nextIndex,
    commit' = commit,
    applied' = applied,
    role' = role,
    term' = term,
    leader' = leader,
    votes' = votes,
    voteCalls' = voteCalls,
    appendCalls' = appendCalls,
    elected' = elected,
    restarts' = restarts,
    keepVotes,
  }

  // A leader sends what the peer should have nextIndex. It has one request to each
  // peer on the way at a time.
  action sendAppend(from: int, peer: int): bool = {
    val mine = log.get(from)
    val start = nextIndex.get(from).get(peer)
    all {
      from != peer,
      role.get(from) == "Leader",
      not(appendCalls.exists(c => c.live and c.from == from and c.to == peer and c.term == term.get(from))),
      appendCalls' = appendCalls.union(Set({
        from: from, to: peer, term: term.get(from),
        prev: start - 1, prevTerm: termAt(mine, start - 1),
        entries: mine.slice(start - 1, larger(start - 1, smaller(mine.length(), start - 1 + BATCH))),
        commit: commit.get(from),
        live: true, answered: false, replyTerm: 0, success: false, lastLog: 0
      })),
      role' = role,
      term' = term,
      leader' = leader,
      votes' = votes,
      voteCalls' = voteCalls,
      elected' = elected,
      restarts' = restarts,
      keepVotes,
      keepLogs,
      keepLeading,
    }
  }

  action receiveAppend(call: AppendCall): bool = {
    val n = call.to
    val mine = log.get(n)
    val old = call.term < term.get(n)
    val newer = call.term > term.get(n)
    val fits = call.prev == 0 or (call.prev <= mine.length() and termAt(mine, call.prev) == call.prevTerm)
    val success = not(old) and fits
    // Keep what already agrees. Cut the log only at an entry that differs.
    val same = call.entries.indices().forall(i => termAt(mine, call.prev + 1 + i) == call.entries[i].term)
    val after = if (not(success) or same) mine else upTo(mine, call.prev).concat(call.entries)
    val done = if (success) larger(commit.get(n), smaller(call.commit, after.length())) else commit.get(n)
    all {
      not(call.answered),
      // A candidate made by timeoutNow stays one when it meets this term's leader.
      role' = if (newer) role.set(n, "Follower") else role,
      term' = if (newer) term.set(n, call.term) else term,
      leader' = if (old) leader else leader.set(n, call.from),
      log' = log.set(n, after),
      commit' = commit.set(n, done),
      applied' = applied.set(n, commandsIn(upTo(after, done))),
      appendCalls' = appendCalls.exclude(Set(call)).union(
        if (call.live) Set({
          ...call, answered: true, success: success, lastLog: mine.length(),
          replyTerm: larger(call.term, term.get(n))
        }) else Set()),
      votes' = votes,
      voteCalls' = voteCalls,
      elected' = elected,
      restarts' = restarts,
      keepVotes,
      keepLeading,
    }
  }

  action receiveAppendReply(call: AppendCall): bool = {
    val n = call.from
    val leads = role.get(n) == "Leader" and term.get(n) == call.term
    val behind = leads and call.replyTerm > call.term
    val stored = leads and not(behind) and call.success and call.entries.length() > 0
    val last = call.prev + call.entries.length()
    val refused = leads and not(behind) and not(call.success)
    val old = nextIndex.get(n).get(call.to)
    val has = if (stored) matched.get(n).set(call.to, larger(last, matched.get(n).get(call.to))) else matched.get(n)
    // A leader counts copies only for entries of its own term.
    val ready = 1.to(log.get(n).length()).filter(i => and {
      i > commit.get(n),
      termAt(log.get(n), i) == term.get(n),
      majority(SERVERS.filter(p => has.get(p) >= i)),
    })
    val done = if (leads and not(behind)) ready.fold(commit.get(n), larger) else commit.get(n)
    all {
      call.answered,
      appendCalls' = appendCalls.exclude(Set(call)),
      role' = if (behind) role.set(n, "Follower") else role,
      leader' = if (behind) leader.set(n, NOBODY) else leader,
      nextIndex' = nextIndex.set(n, nextIndex.get(n).set(call.to,
        if (stored) last + 1
        else if (refused) larger(1, smaller(old - 1, call.lastLog + 1))
        else old)),
      matched' = matched.set(n, has),
      commit' = commit.set(n, done),
      applied' = applied.set(n, commandsIn(upTo(log.get(n), done))),
      log' = log,
      term' = term,
      votes' = votes,
      voteCalls' = voteCalls,
      elected' = elected,
      restarts' = restarts,
      commands' = commands,
      keepVotes,
    }
  }

  // The network loses a request or its answer. The leader can send again.
  action loseAppend(call: AppendCall): bool = all {
    call.live,
    appendCalls' = appendCalls.exclude(Set(call)),
    role' = role,
    term' = term,
    leader' = leader,
    votes' = votes,
    voteCalls' = voteCalls,
    elected' = elected,
    restarts' = restarts,
    keepVotes,
    keepLogs,
    keepLeading,
  }

  // A server stops and starts again with its disk. Requests that it sent can
  // still arrive, but nobody waits for their answers.
  action restart(n: int): bool = all {
    restarts < MAX_RESTARTS,
    restarts' = restarts + 1,
    role' = role.set(n, "Follower"),
    leader' = leader.set(n, NOBODY),
    commit' = commit.set(n, 0),
    applied' = applied.set(n, []),
    votes' = votes.set(n, Set()),
    voteCalls' = voteCalls.filter(c => c.from != n or not(c.answered))
      .map(c => if (c.from == n) { ...c, live: false } else c),
    appendCalls' = appendCalls.filter(c => c.from != n or not(c.answered))
      .map(c => if (c.from == n) { ...c, live: false } else c),
    term' = term,
    log' = log,
    elected' = elected,
    keepVotes,
    keepLeading,
  }

  action step = any {
    { nondet server = oneOf(SERVERS) timeoutNow(server) },
    { nondet server = oneOf(SERVERS) restart(server) },
    { nondet server = oneOf(SERVERS) propose(server) },
    { nondet from = oneOf(SERVERS) nondet peer = oneOf(SERVERS) sendAppend(from, peer) },
    { nondet call = oneOf(voteCalls) receiveVote(call) },
    { nondet call = oneOf(voteCalls) receiveVoteReply(call) },
    { nondet call = oneOf(appendCalls) receiveAppend(call) },
    { nondet call = oneOf(appendCalls) receiveAppendReply(call) },
    { nondet call = oneOf(appendCalls) loseAppend(call) },
  }

  // Never two leaders in one term.
  val oneLeaderPerTerm = elected.forall(a => elected.forall(b => a._1 == b._1 implies a._2 == b._2))
  // Two servers never commit different entries at the same place.
  val sameCommits = SERVERS.forall(a => SERVERS.forall(b => {
    val both = smaller(commit.get(a), commit.get(b))
    upTo(log.get(a), both) == upTo(log.get(b), both)
  }))
  // Two logs with the same term at some place agree up to that place.
  val sameLogs = SERVERS.forall(a => SERVERS.forall(b =>
    1.to(smaller(log.get(a).length(), log.get(b).length())).forall(i =>
      termAt(log.get(a), i) == termAt(log.get(b), i) implies
        upTo(log.get(a), i) == upTo(log.get(b), i))))
  val safe = oneLeaderPerTerm and sameCommits and sameLogs
}
