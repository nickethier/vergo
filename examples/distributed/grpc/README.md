# A gRPC service on a network that breaks

A client reserves goods over gRPC. If the connection breaks, it cannot know
whether the server has made the reservation, so it asks again. The server must
take each order out of the stock only once.

This example is a module of its own, so that Vergo does not depend on gRPC. It
runs gRPC's own client and server, unchanged, on connections from
[`simnet.Streams`](../../../pkg/simnet/#connections). Run it in this directory.

```sh
vergo verify
```

- [stock.go](stock.go) has the service and the call.
- [stock.qnt](stock.qnt) is the model. It uses [stream.qnt](stream.qnt), which
  `vergo model add stream` copied here.
- [stock_mbt_test.go](stock_mbt_test.go) connects them.

## What is different from HTTP

- **The first messages.** On a new connection, HTTP/2 exchanges settings before
  the first request. The model has no step for that. `reserve` in the test
  delivers the settings, and leaves the request on its way.
- **What is on its way.** gRPC also sends bytes for its own bookkeeping, so the
  test does not compare them with the model. It compares the stock, the
  reservations and what the client knows.
- **Timeouts.** All calls share one connection. A call that times out does not
  close it, but sends a message to cancel the call. If the request and that
  message arrive together, gRPC may or may not run the handler. A model would
  have to allow both, so this one has no timeouts. The
  [payment example](../payment/) has them, over HTTP.

To see a failure, change the `if` in `Server.Reserve` to `if true`. The steps of
such a run are kept in `testdata/stock`.
