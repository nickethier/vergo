// A client asks a server to add one to a total. Messages can get lost or
// arrive twice, so the client asks again until it has an answer. The server
// must still count each request only once.
module counter {
  import network as net from "./network"

  type Message = Add(int) | Done(int) // the number of the request

  var messages: Set[net::Packet[Message]] // sent, and not yet delivered or lost
  var nextID: int                         // for the next message
  var asked: int                          // requests that the client made
  var answered: Set[int]                  // requests that have an answer
  var counted: Set[int]                   // requests that the server has counted
  var total: int

  action init = all {
    messages' = Set(), nextID' = 1,
    asked' = 0, answered' = Set(),
    counted' = Set(), total' = 0,
  }

  // The client makes a new request.
  action ask = all {
    asked < 2,
    asked' = asked + 1,
    send(messages, Add(asked + 1)),
    answered' = answered, counted' = counted, total' = total,
  }

  // The client has waited long enough and sends a request again.
  action retry(request: int): bool = all {
    send(messages, Add(request)),
    asked' = asked, answered' = answered, counted' = counted, total' = total,
  }

  // A message arrives. The server answers a request, also the second time.
  action deliver(id: int): bool = {
    val rest = net::remove(messages, id)
    val message = messages.filter(m => m.id == id).getOnlyElement().body
    all {
      asked' = asked,
      match message {
        | Add(n) => all {
            send(rest, Done(n)),
            counted' = counted.union(Set(n)),
            total' = if (counted.contains(n)) total else total + 1,
            answered' = answered,
          }
        | Done(n) => all {
            messages' = rest, nextID' = nextID,
            answered' = answered.union(Set(n)),
            counted' = counted, total' = total,
          }
      },
    }
  }

  action lose(id: int): bool = all {
    messages' = net::remove(messages, id), nextID' = nextID,
    asked' = asked, answered' = answered, counted' = counted, total' = total,
  }

  action duplicate(id: int): bool = all {
    messages' = net::duplicate(messages, id, nextID), nextID' = nextID + 1,
    asked' = asked, answered' = answered, counted' = counted, total' = total,
  }

  action send(others: Set[net::Packet[Message]], message: Message): bool = all {
    messages' = others.union(Set({ id: nextID, body: message })),
    nextID' = nextID + 1,
  }

  action step = any {
    ask,
    { nondet request = 1.to(asked).exclude(answered).oneOf() retry(request) },
    { nondet id = net::ids(messages).oneOf() deliver(id) },
    { nondet id = net::ids(messages).oneOf() lose(id) },
    { nondet id = net::ids(messages).oneOf() duplicate(id) },
  }

  val countsOnce = total == counted.size() and total <= asked
}
