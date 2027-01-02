# Paying once over HTTP

A client pays an order over HTTP. If the connection breaks or no answer comes in
time, it cannot know whether the server has charged the card, so it asks again.
The server must charge each order only once.

- [payment.go](payment.go) has the client and the server. They use `net/http`.
- [payment.qnt](payment.qnt) is the model. It uses [stream.qnt](stream.qnt),
  which `vergo model add stream` copied here.
- [payment_mbt_test.go](payment_mbt_test.go) connects them. Go's own HTTP client
  and server run in it, on connections from [`simnet.Streams`](../../../pkg/simnet/#connections).

The guide [Test code that sends messages](../../../docs/quint-messages.md#services-that-talk-http)
explains it. From the repository root, run

```sh
vergo verify payment-model payment-go
```

To see a failure, change `if !s.paid[order]` in `Server.ServeHTTP` to `if true`.
A request then charges again if it arrives after its client has given up and
asked once more. Such a run is kept in `testdata/payment`, so the test finds this
bug before it tries new runs.

The test compares only orders that the server knows, its charges, what the client
knows and what is on its way. The client's own waiting is left out, because the
code does not show it.
