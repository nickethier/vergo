# A counter whose messages can get lost

A client asks a server to add one to a total, and asks again if no answer comes.
Messages can get lost, arrive twice or overtake each other. The server must
still count each request only once.

- [counter.go](counter.go) has the client and the server.
- [counter.qnt](counter.qnt) is the model. It uses [network.qnt](network.qnt),
  which `vergo model add network` copied here.
- [counter_mbt_test.go](counter_mbt_test.go) connects them. `vergo connect`
  wrote it, and the handlers and `Snapshot` were filled in by hand.

The guide [Test code that sends messages](../../../docs/quint-messages.md)
explains it step by step. From the repository root, run

```sh
vergo verify counter-model counter-go
```

To see a failure, change the `if` in `Server.Receive` to `if true`. The test
then counts a repeated request twice. The steps of such a run are kept in
`testdata/counter`, so the test finds this bug before it tries new runs.
