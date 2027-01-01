# Test code that sends messages

Messages between two servers can get lost, arrive twice or overtake each other.
Ordinary tests rarely try that. With a Quint model you can let Vergo choose when
each message arrives, and run your real code through many such orders.

This guide builds the [counter example](../examples/distributed/counter/). It
expects that you have [installed Quint](quint-testing.md#start-with-the-deadline-example)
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

`vergo model add` without a name lists the other parts. They cover connections,
servers that crash, leases and deadlines.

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

## Services that talk HTTP

HTTP and gRPC use connections. Messages on a connection arrive in order and only
once, but the connection can break, or an answer can take too long. The client
then does not know whether the server did the work.

The [payment example](../examples/distributed/payment/) has a client that pays an
order, and asks again until it gets an answer. The server must charge once. Its
model uses `stream.qnt`, which `vergo model add stream` copies. Each connection
in the model has a list of messages on their way in each direction.

```quint
var conns: int -> tcp::Stream[int] // every connection, numbered from one

action clientTimesOut = all {
  waiting, last < 6,
  conns' = conns.setBy(last, c => tcp::giveUp(c)),
  waiting' = false, order' = order, confirmed' = confirmed, serverSame,
}
```

The test runs Go's own HTTP server and client on `simnet.Streams`.

```go
d.network = simnet.NewStreams()
listener, err := d.network.Listen("shop")
// ...
go d.http.Serve(listener)
transport := &http.Transport{DialContext: d.network.Dialer("customer")}
```

| Action | In the test |
| --- | --- |
| `requestArrives` | `stream.ToServer.Deliver()` |
| `answerArrives` | `stream.ToClient.Deliver()` |
| `connectionBreaks` | `stream.Reset()` |
| `clientTimesOut` | `time.Sleep(client.Timeout)`, which costs no real time |

If the server forgets to check for a repeated order, Vergo finds a run like this
one.

```text
       start                    charges = 0, confirmed = 0, conns = {}, order = 0, paid = Set(), waiting = false
    1  pay()                    conns = Map(1 -> {open: true, toClient: [], toServer: [1]}), order = 1, waiting = true
    2  clientTimesOut()         conns[1].open = false, waiting = false
    3  requestArrives(conn: 1)  charges = 1, conns[1].toServer = [], paid gains 1
    4  retry()                  conns[2] = {open: true, toClient: [], toServer: [1]}, waiting = true
    5  requestArrives(conn: 2)  conns[2].toClient[0] = 1, conns[2].toServer = []   <-- they differ here

  After step 5:
    charges   model 1   code 2
```

The first request arrived after the client had given up, and the second one
charged again. The [reference for connections](../pkg/simnet/README.md#connections)
has the details. The [gRPC example](../examples/distributed/grpc/) shows what is
different there.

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
- **A library with a transport of its own.** Write a transport that holds each
  message. The [raft example](../examples/distributed/raft/) does this.
- **Logs from a running system.** [`pkg/trace`](../pkg/trace/) checks events that
  you recorded, without choosing their order.

## Distributed services

Start with this guide. It connects a client and a server through a network that loses and repeats messages. The [payment example](../examples/distributed/payment/) does the same for Go's HTTP client and server, with connections that break, and the [gRPC example](../examples/distributed/grpc/) for gRPC.

The [durable outbox](../examples/distributed/outbox/) runs a coordinator and a ledger worker in one Go test. The [Quint parts](../specs/) model unreliable delivery, recovery and fencing, and `vergo model add` copies them into your module. Use [simnet](../pkg/simnet/) to schedule the same faults in Go. For collected logs, [trace.MonitorFile](../pkg/trace/monitor.go) orders events by local sequence and message dependencies and checks a deterministic Quint monitor at every prefix. [Exhaustive mode](../pkg/trace/README.md) checks all causal orders of a declared log within an explicit budget.

The [heartbeat example](../examples/distributed/probe/) runs a binary protocol over `net.PacketConn`. Its [node clocks](../pkg/simclock/) let Quint choose which happens first when a reply arrives at the exact read deadline.

The [raft example](../examples/distributed/raft/) tests code that Vergo's authors did not write. It runs three servers of the hashicorp/raft library and decides when each message arrives, is lost or comes late.

The [fenced lease](../examples/distributed/fenced/) shows when an expired writer can still act. Follow the lease through issuer recovery, reorder datagrams and check every causal order of a delayed write. The issuer also requires [bounded reachability witnesses](quint-reference.md#require-bounded-reachability) for both grants and stale rejection at its nine-step safety bound.

The [external DNS pilot](../research/dns33d/) uses an unchanged Go DNS server and an independent wire codec. The [TURN pilot](../research/turn34c/) races replies against client deadlines and checks that retries reuse existing allocations. Each pilot has its own Go module and verification manifest.

The repository's root manifest includes the five distributed examples in its own module. Full self-verification requires Quint 0.35.0 and Java 21 in addition to Go and Lean. `vergo setup -quint` installs Lean, Quint and Quint's evaluator. Java is for the bounded checks and temporal checks, and you install it yourself. Quint downloads Apalache at the first bounded check.
