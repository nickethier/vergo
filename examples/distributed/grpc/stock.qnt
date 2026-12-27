// A client reserves goods over gRPC. If the connection breaks, it cannot know
// whether the server has made the reservation, so it asks again. The server
// must take each order out of the stock only once.
module stock {
  import stream as tcp from "./stream"

  // Messages are the numbers of the orders.
  var conn: tcp::Stream[int] // the client's current connection
  var confirmed: int         // orders that the client knows are reserved
  var reserved: Set[int]     // orders that the server knows
  var left: int              // goods in stock

  action init = all {
    conn' = { ...tcp::dial, open: false }, confirmed' = 0, reserved' = Set(), left' = 10,
  }

  val idle = conn.toServer.length() + conn.toClient.length() == 0

  // The client asks for its next order, or again for one that has no answer.
  // It dials first if it has no connection.
  action reserve = all {
    idle, confirmed < 4,
    conn' = tcp::request(if (conn.open) conn else tcp::dial, confirmed + 1),
    confirmed' = confirmed, reserved' = reserved, left' = left,
  }

  action requestArrives = all {
    conn.toServer.length() > 0,
    val order = conn.toServer[0]
    all {
      conn' = tcp::answer(tcp::requestArrives(conn), order),
      reserved' = reserved.union(Set(order)),
      left' = if (reserved.contains(order)) left else left - 1,
    },
    confirmed' = confirmed,
  }

  action answerArrives = all {
    conn.toClient.length() > 0,
    conn' = tcp::answerArrives(conn), confirmed' = confirmed + 1,
    reserved' = reserved, left' = left,
  }

  action connectionBreaks = all {
    conn.open,
    conn' = tcp::break(conn),
    confirmed' = confirmed, reserved' = reserved, left' = left,
  }

  action step = any { reserve, requestArrives, answerArrives, connectionBreaks }

  val takesOnce = left == 10 - reserved.size() and confirmed <= reserved.size()
}
