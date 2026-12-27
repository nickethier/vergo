# Test code that sends messages

Messages between two servers can get lost, arrive twice or overtake each other.
Ordinary tests rarely try that. With a Quint model you can let Vergo choose when
each message arrives, and run your real code through many such orders.

This guide builds the [counter example](../examples/distributed/counter/). It
expects that you have [installed Quint](quint-testing.md#start-in-a-fresh-module)
and know what a model is.

You need two parts that belong together:

- `network.qnt`, a small Quint module with the set of messages on their way.
- [`pkg/simnet`](../pkg/simnet/), a Go package that holds the messages of your
  code until the test delivers or loses them.

## The code

A client asks a server to add one to a total. It asks again if no answer comes.
The server must still count each request once. Both sides get a function that
sends a message, so that a test can pass its own.

```go
// NewServer takes a function that sends a message to the client.
func NewServer(send func(Message)) *Server {
	return &Server{send: send, counted: make(map[int]bool)}
}

func (s *Server) Receive(m Message) {
	if !s.counted[m.Request] {
		s.counted[m.Request] = true
		s.total++
	}
	s.send(Message{Request: m.Request, Done: true})
}
```

## The model

Copy the network into the directory of your model. Quint imports files by path,
so the file has to be in your module.

```sh
vergo model add network -dir counter
```

`vergo model add` without a name lists the other parts. They cover servers that
crash, leases and deadlines.

The model keeps the messages in a variable. Each message has a number of its
own, because the same request can be on its way twice.

```quint
import network as net from "./network"

type Message = Add(int) | Done(int) // the number of the request

var messages: Set[net::Packet[Message]] // sent, and not yet delivered or lost
var nextID: int                         // for the next message
```

Every way in which the network can treat a message is an action. This one loses
it. The last lines of the model let Quint pick any message.

```quint
action lose(id: int): bool = all {
  messages' = net::remove(messages, id), nextID' = nextID,
  asked' = asked, answered' = answered, counted' = counted, total' = total,
}

action step = any {
  ask,
  { nondet request = 1.to(asked).exclude(answered).oneOf() retry(request) },
  { nondet id = net::ids(messages).oneOf() deliver(id) },
  { nondet id = net::ids(messages).oneOf() lose(id) },
  { nondet id = net::ids(messages).oneOf() duplicate(id) },
}
```

Messages overtake each other without an action for it, because `deliver` can
pick any of them. The [whole model](../examples/distributed/counter/counter.qnt)
has about 80 lines.

## The test

```sh
vergo connect -spec counter/counter.qnt -invariant countsOnce
```

Fill in the test that this writes. `Reset` starts both sides with a
`simnet.Router` between them.

```go
d.network = new(simnet.Router[Message])
d.client = NewClient(func(m Message) { d.network.Send("client", "server", m) })
d.server = NewServer(func(m Message) { d.network.Send("server", "client", m) })
```

The router numbers messages from one, as the model does. The actions then take
one line or two each.

| Action | In the test |
| --- | --- |
| `deliver` | `m, err := d.network.Deliver(in.ID)`, then pass `m.Body` to the side named in `m.To` |
| `lose` | `return d.network.Drop(in.ID)` |
| `duplicate` | `_, err := d.network.Duplicate(in.ID)` |

`Snapshot` reads the messages back with `d.network.Pending()`. The test then
also notices if your code sends too much, or nothing. The
[finished test](../examples/distributed/counter/counter_mbt_test.go) shows it.

## What it finds

Take the check for a repeated request out of the server, and run `vergo verify`.

```text
✗ counter-go: the code and the model disagree
  43 of 50 sequences of steps failed. This is the first:
  ...
  After step 15:
    total   model 2   code 3
```

The steps above that show the request that arrived twice.
[Keep them as a test](quint-testing.md#keep-a-failure-as-a-test) once the code
is right.

## Other kinds of services

- **Goroutines.** Give each server an inbox channel, and let `deliver` send to
  it. Vergo waits until every goroutine is idle before it compares the state.
  The [outbox example](../examples/distributed/outbox/) does this. Its servers
  also crash and lose what they had not saved, with `recovery.qnt` in the model
  and `simnet.Store` in Go.
- **UDP.** If your code uses a `net.PacketConn`, pass it one from
  `simnet.NewNetwork`. Your own encoding and read deadlines then run in the test.
  The [heartbeat example](../examples/distributed/probe/) does this.
- **Timeouts.** [`pkg/simclock`](../pkg/simclock/) is a clock for one server, with
  timers, tickers, sleeps and context timeouts. They fire when the model says
  so, so a reply and a timeout can race.
- **Partitions.** `net::partition` and `net::reachable` in the model go with
  `Partition` and `Heal` of the router.
- **HTTP, gRPC and other TCP connections.** `simnet` has no connections yet.
  Put the function that sends a request behind an interface or a function value,
  as above, and test the code on both sides of it. The
  [raft example](../examples/distributed/raft/) does this for a library.
- **Logs from a running system.** [`pkg/trace`](../pkg/trace/) checks events that
  you recorded, without choosing their order.
