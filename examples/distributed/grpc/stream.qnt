// Copied from Vergo with vergo model add stream. You can change it.
// One connection between a client and a server, as with TCP or HTTP. Messages
// arrive in order and once, until the connection breaks. Then what was on its
// way is lost, and the client cannot know what the server has read.
module stream {
  // toServer and toClient hold what is on its way, the oldest first.
  type Stream[a] = { open: bool, toServer: List[a], toClient: List[a] }

  pure def dial: Stream[a] = { open: true, toServer: [], toClient: [] }

  // The client sends a request. The server sends an answer, which nobody gets
  // if the client has given up.
  pure def request(s: Stream[a], message: a): Stream[a] =
    if (s.open) { ...s, toServer: s.toServer.append(message) } else s
  pure def answer(s: Stream[a], message: a): Stream[a] =
    if (s.open) { ...s, toClient: s.toClient.append(message) } else s

  // The oldest message arrives. The caller guards that there is one, and reads
  // it as s.toServer[0] or s.toClient[0].
  pure def requestArrives(s: Stream[a]): Stream[a] =
    { ...s, toServer: s.toServer.tail() }
  pure def answerArrives(s: Stream[a]): Stream[a] =
    { ...s, toClient: s.toClient.tail() }

  // Both sides lose the connection and all that was on its way.
  pure def break(s: Stream[a]): Stream[a] =
    { open: false, toServer: [], toClient: [] }

  // The client closes the connection, after a timeout for example. A request
  // that it has sent can still arrive.
  pure def giveUp(s: Stream[a]): Stream[a] =
    { ...s, open: false, toClient: [] }
}
