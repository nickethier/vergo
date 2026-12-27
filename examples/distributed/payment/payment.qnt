// A client pays orders over HTTP. If the connection breaks or no answer comes,
// it cannot know whether the server has charged the card, so it asks again.
// The server must charge each order only once.
module payment {
  import stream as tcp from "./stream"

  // Messages are the numbers of the orders.
  var conns: int -> tcp::Stream[int] // every connection, numbered from one
  var order: int                     // that the client is paying, or 0
  var waiting: bool                  // for an answer, and not before a retry
  var confirmed: int                 // orders that the client knows are paid
  var paid: Set[int]                 // orders that the server knows are paid
  var charges: int

  action init = all {
    conns' = Map(), order' = 0, waiting' = false, confirmed' = 0,
    paid' = Set(), charges' = 0,
  }

  val last = conns.keys().size()

  // The client uses its last connection again if it still works.
  def send(n: int): int -> tcp::Stream[int] =
    if (last > 0 and conns.get(last).open)
      conns.setBy(last, c => tcp::request(c, n))
    else conns.put(last + 1, tcp::request(tcp::dial, n))

  action serverSame = all { paid' = paid, charges' = charges }

  action pay = all {
    order == 0, confirmed < 3,
    order' = confirmed + 1, waiting' = true, conns' = send(confirmed + 1),
    confirmed' = confirmed, serverSame,
  }

  action retry = all {
    order > 0, not(waiting),
    waiting' = true, conns' = send(order),
    order' = order, confirmed' = confirmed, serverSame,
  }

  // A request can arrive long after the client has given up.
  action requestArrives(conn: int): bool = {
    val n = conns.get(conn).toServer[0]
    all {
      conns' = conns.setBy(conn, c => tcp::answer(tcp::requestArrives(c), n)),
      paid' = paid.union(Set(n)),
      charges' = if (paid.contains(n)) charges else charges + 1,
      order' = order, waiting' = waiting, confirmed' = confirmed,
    }
  }

  action answerArrives = all {
    waiting, conns.get(last).toClient.length() > 0,
    conns' = conns.setBy(last, c => tcp::answerArrives(c)),
    order' = 0, waiting' = false, confirmed' = confirmed + 1, serverSame,
  }

  action connectionBreaks = all {
    waiting, last < 6,
    conns' = conns.setBy(last, c => tcp::break(c)),
    waiting' = false, order' = order, confirmed' = confirmed, serverSame,
  }

  action clientTimesOut = all {
    waiting, last < 6,
    conns' = conns.setBy(last, c => tcp::giveUp(c)),
    waiting' = false, order' = order, confirmed' = confirmed, serverSame,
  }

  action step = any {
    pay,
    retry,
    {
      nondet conn = conns.keys().filter(c => conns.get(c).toServer.length() > 0).oneOf()
      requestArrives(conn)
    },
    answerArrives,
    connectionBreaks,
    clientTimesOut,
  }

  val chargesOnce = charges == paid.size() and confirmed <= charges
}
